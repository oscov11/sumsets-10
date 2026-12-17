"""Cross-check this release's source declarations against the Lean axiom trace."""
import re
from pathlib import Path
from collections import Counter

root = Path(__file__).resolve().parent
permitted = {'propext', 'Classical.choice', 'Quot.sound', 'Lean.ofReduceBool'}
def require(condition, label):
    if not condition:
        raise SystemExit('FAIL ' + label)

declared = []
for path in sorted(root.glob('*.lean')):
    text = path.read_text(encoding='utf-8')
    require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern)\b', text), path.name)
    # This project uses plain theorem declarations within a single namespace.
    ns = ''
    for line in text.splitlines():
        if line.startswith('namespace '):
            ns = line.split()[1]
        if line.startswith('end '):
            ns = ''
        if re.search(r'\b(?:theorem|lemma)\b', line.split('--')[0]):
            require(line.startswith('theorem ') and ns, 'unrecognized declaration in ' + path.name)
            declared.append(ns + '.' + line.split()[1])
require(len(declared) == len(set(declared)) and declared, 'distinct theorem names')
commands = [line.split()[2] for line in (root/'Audit.lean').read_text(encoding='utf-8').splitlines()
            if line.startswith('#print axioms ')]
require(Counter(commands) == Counter(declared), 'theorem coverage of Audit.lean')
traced = {}
for line in (root/'audit.log').read_text(encoding='utf-8').splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    require(match, 'unrecognized Lean output ' + line)
    name = match.group(1)
    deps = set(match.group(2).split(', ')) if match.group(2) else set()
    require(name not in traced and deps <= permitted, 'duplicate name or unexpected axiom ' + name)
    traced[name] = deps
require(set(traced) == set(declared), 'theorem coverage of audit.log')
print('Explicitly declared theorems checked', len(declared))
print('No additional axiom declarations, unsafe declarations or proof placeholders in Lean sources')
print('Axiom-free theorems', sum(not deps for deps in traced.values()))
print('Theorems without Lean.ofReduceBool', sum('Lean.ofReduceBool' not in deps for deps in traced.values()))
print('Theorems by axiom dependency, including transitive dependencies')
for dep in sorted(permitted):
    print(dep, sum(dep in deps for deps in traced.values()))
print('PASS')

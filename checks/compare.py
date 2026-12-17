"""Compare the exported Lean values, independent enumerations and published overlap."""
import csv
from pathlib import Path
base = Path(__file__).resolve().parent
def read(p):
    with p.open(encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    if [int(a['n']) for a in rows] != list(range(10,57)):
        raise ValueError(f'Unexpected n values in {p}')
    return [int(a['s_10_n']) for a in rows]
formal = read(base.parent/'lean'/'formal.csv')
counts = read(base/'column.csv')
if formal != counts: raise ValueError('Lean and C++ disagree')
# k=10 entries displayed explicitly in the report at https://www.erdosproblemaday.com/report/840
overlap = [47,47,47,49,51,51,51,51,51,51,51]
if formal[27-10:38-10] != overlap: raise ValueError('Mismatch in n=27..37')
print('PASS. Formal values match C++ for all 47 entries from 10 to 56.')
print('PASS. The eleven displayed entries from 27 to 37 match the working report.')

"""Rebuild the figure with python3 diagram.py (ReportLab 4)."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as col
from itertools import combinations_with_replacement
from collections import Counter
import math
c=Canvas('pairs.pdf',pagesize=(458,135),invariant=True)
c.setTitle("Equal sums as pairs of marks with a common midpoint")
c.setAuthor("Óscar Carlos de la Cuesta López")
ink, accent, light=map(col,['#162C42','#A93E25','#98A8B1'])
def line(X,key,base):
 pairs=list(combinations_with_replacement(X,2))
 freq=Counter(x+y for x,y in pairs)
 s,= [z for z,n in freq.items() if n>1]
 f=lambda x:28+8.37*(x-1)
 c.setLineWidth(.65)
 c.setStrokeColor(light)
 c.line(f(1),base,f(max(X)),base)
 for i in range(1,max(X)+1):
  c.line(f(i),base,f(i),base-2)
 c.setFillColor(ink);c.setFont('Times-BoldItalic',13)
 c.drawString(5,base-3,key)
 c.setLineWidth(1.15); c.setStrokeColor(accent)
 involved=set()
 for x,y in pairs:
  if x+y!=s:continue
  involved.update([x,y])
  h=(y-x)*2.65
  c.bezier(f(x),base,f(x),base+h,f(y),base+h,f(y),base)
 c.setFillColor(accent);c.setFont("Helvetica-Bold",9)
 c.drawRightString(f(min(involved))-8,base+12,f'Sum {s}')
 for x in X:
  c.setFillColor(accent if x in involved else ink)
  if x in involved:c.rect(f(x)-2.5,base-2.5,5,5,fill=1,stroke=0)
  else:c.circle(f(x),base,2.4,stroke=0,fill=1)
  c.setFont('Helvetica',8.8)
  c.drawCentredString(f(x),base-13,str(x))
line([1,2,8,12,28,30,33,42,45,47],'A',89)
line([1,2,5,13,19,29,42,44,49,51],'F',24)
c.showPage();c.save()

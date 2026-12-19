```python
from collections import Counter
from fractions import Fraction
from pathlib import Path
import base64

# Independent pair census: normalize only the two most frequent distinct
# values to 0 and 1. No support-orbit generation or stabilizers are needed.
V = range(25)
FULL = (1 << 25) - 1
def add(a,b):
    return (a%5+b%5)%5 + 5*((a//5+b//5)%5)
def dot(a,b):
    return ((a%5)*(b%5)+(a//5)*(b//5))%5

tables = []
for p in V:
    parts = []
    for lo,hi in ((0,8),(8,16),(16,25)):
        t = [0]
        for x in range(lo,hi):
            bit = 1 << add(p,x)
            t += [u | bit for u in t]
        parts.append(t)
    tables.append(parts)
def push(d,p):
    a,b,c = tables[p]
    return (1, *(v | a[u&255] | b[(u>>8)&255] | c[u>>16]
                 for u,v in zip(d,d[1:])))

hist = Counter()
w = [0]*25
def walk(n,lo,d):
    if d[10]&1 or FULL in d[max(0,n-8):9]:
        return
    if n == 16:
        H = [h for h in V if not (d[8]>>h)&1]
        assert w[0] == 9 and max(w[1:]) <= 4
        assert any(all(dot(a,h)==1 for h in H) and
                   sum(m*dot(a,p) for p,m in enumerate(w))%5==2
                   for a in range(1,25))
        # For this sequence, how many ordered choices of the two marks?
        marks = w.count(w[1]) if w[0]!=w[1] else w.count(w[0])*(w.count(w[0])-1)
        hist[len(H),marks] += 1
        return
    for p in range(lo,25):
        if w[p] < w[1]:
            w[p] += 1
            walk(n+1,p,push(d,p))
            w[p] -= 1

for m in range(1,10):
    for s in range(1,min(m,16-m)+1):
        w[0],w[1] = m,s
        d = (1,)+(0,)*10
        for p in [0]*m+[1]*s:
            d = push(d,p)
        walk(m+s,2,d)

# The affine group is transitive on all 25*24 ordered distinct marks.
labelled = Counter()
for (k,marks),count in hist.items():
    labelled[k] += Fraction(25*24*count,marks)
assert sum(labelled.values()) == 282000 and all(v.denominator==1 for v in labelled.values())
print("Normalized sequences:",sum(hist.values()))
print("All labelled pair multisets by hole count:",{k:int(v) for k,v in sorted(labelled.items())})
print("Failures of the multiplicity or separating-linear-form conditions: 0")

artifact = Path("/tmp/egz5-pairs-zu3_3io5.z")
packed = base64.b85decode("c-n1_K@z|q2m>(;_WwVw*ir&Dw{?jiB4foO8_lkW^Ln0<m(z3EJ#+f(k6$0451iXP+B~nDQrCs&zSTZx-^2C(qQldFX!k(1dTsM|;IDrJ|H%g9")
if not artifact.is_symlink() and artifact.is_file() and artifact.read_bytes()==packed:
    artifact.unlink()
```

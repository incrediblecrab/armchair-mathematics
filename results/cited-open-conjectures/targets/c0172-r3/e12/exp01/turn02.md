```python
from pathlib import Path
import sys
work=Path("/tmp/twohub_lvs_mp0p")
sys.path.insert(0,str(work))
from transfer import *
E,F,gaps=load(work/"tables")
(work/"marked.py").write_text(r'''
from transfer import *
from operator import and_, or_
from functools import reduce
from itertools import permutations
W=N//4
assert all(states[i][0]==i//W for i in range(N))
def marked(p,h):
    return tuple(sum(bit(d,r,(1<<c)|(1<<r),b|(1<<d)) for d in range(4)
                     if sat(a|(1<<h)|(1<<d))==15)
                 for c,r,a,b in states[p*W:(p+1)*W])
def restrict(B,q):
    if q is None: return B
    mask=(1<<W)-1
    return tuple((b>>(q*W))&mask for b in B)
def mini(L):
    out=[]
    for A in sorted(set(L),key=mass):
        if not any(le(B,A) for B in out): out.append(A)
    return out
def segment(gaps,p,q,h=3):
    return [mini(restrict(post(marked(p,h),G),q) for G in group)
            for group in gaps]
def combine(L,R):
    return [mini(post(A,B) for i in range(4) for j in range(4)
                 if min(3,i+j)==k for A in L[i] for B in R[j])
            for k in range(4)]
def info(L):
    return [(len(g),min(map(mass,g)),max(map(mass,g))) if g else (0,0,0) for g in L]
''')
from marked import *
a,b,c=[segment(gaps,p,q) for p,q in [(0,1),(1,2),(2,None)]]
print("segment tables (count,min,max)",info(a),info(b),info(c),flush=True)
ab=combine(a,b)
print("two pinned departures",info(ab),flush=True)
save(work/"marks",(a,b,c,ab))
```

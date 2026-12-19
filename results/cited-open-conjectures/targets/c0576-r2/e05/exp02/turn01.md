```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

P = [p for p in product(range(3), repeat=4) if next((x for x in p if x), 0) == 1]
H = [frozenset(j for j,p in enumerate(P) if sum(x*y for x,y in zip(p,n)) % 3 == 0) for n in P]
L = sorted({h & k for h,k in combinations(H,2)}, key=lambda f: tuple(sorted(f)))
S = [frozenset(j for j,p in enumerate(P) if p[i] == 0) for i in range(4)]
LH = np.array([[l <= h for h in H] for l in L], dtype=np.int64)
PH = [(j,i) for i,h in enumerate(H) for j in sorted(h)]
pencil = np.array([[k for k,l in enumerate(L) if j in l and l <= H[i]] for j,i in PH])
planeidx = np.array([i for j,i in PH])
assert (len(P),len(L),len(H),pencil.shape) == (40,130,40,(520,4))
assert (LH.sum(axis=1) == 4).all()
def f(F,T): return max(0,len(F & T)-1)//3
SC = np.array([[f(l,T) for T in S] for l in L])
SB = np.array([[f(h,T) for T in S] for h in H])
def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6

rows = []
for u in range(3):
    for v in combinations_with_replacement(range(-2,3),4):
        c = u + SC @ v
        b0 = 4*u + SB @ v
        for s in range(-2,3):
            b = b0+s
            B = LH @ b
            cut1 = int(c.min())
            cut2 = int((b[planeidx] - c[pencil].sum(axis=1)).min())
            for t in range(-2,3):
                a = 13*u + 4*sum(v) + 4*s + t
                V = int(a**3 - (b**3).sum() - (3*(a-B)*c**2 + 6*c**3).sum())
                Q = int(C3(a-1) - C3(b).sum() + ((1-a+B)*C2(c) - 6*C3(c+1)).sum())
                cuts = (cut1, cut2, int((a-B+3*c).min()))
                rows.append(((u,*v,s,t),V,Q,cuts))
assert len(rows) == 5250
control = next(r for r in rows if r[0] == (1,0,0,0,0,0,0))
assert control[1:3] == (27,60)
print("control (parameters,V,Q,minimum slacks by rank-two interval type):",control)
print("total, V>0, V>0 and Q<0:",len(rows),sum(V>0 for _,V,Q,_ in rows),
      sum(V>0 and Q<0 for _,V,Q,_ in rows))
keep = [r for r in rows if r[1]>0 and min(r[3])>=0]
for name,grp in [
    ("all",keep),
    ("some negative coefficient",[r for r in keep if min(r[0])<0]),
    ("negative coordinate-plane coefficient",[r for r in keep if min(r[0][1:5])<0]),
    ("coordinate-plane coefficients of both signs",[r for r in keep if min(r[0][1:5])<0<max(r[0][1:5])])]:
    print(name,"positive volume passing rank-two cuts:",len(grp))
    if grp:
        m = min(r[2] for r in grp)
        print("negative count, min Q, min-Q multiplicity:",sum(r[2]<0 for r in grp),m,sum(r[2]==m for r in grp))
        print("lowest examples:",sorted(grp,key=lambda r:(r[2],r[1],r[0]))[:5])
print("first failed rank-two cut among positive-volume negatives:",
      Counter(next((i+1 for i,x in enumerate(z) if x<0),"none")
              for _,V,Q,z in rows if V>0 and Q<0))
```

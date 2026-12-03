```python
import itertools as it
import math
import pickle
import tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="harborth15_"))
print("Work directory:", work, flush=True)
lib = r'''
from itertools import product, combinations
FULL = (1 << 25) - 1
LOW = [sum(1 << p for p in range(25) if p%5 < 5-x) for x in range(5)]
def shift(w,p):
    x,y = p%5,p//5
    v = ((w & LOW[x]) << x) | ((w & (FULL ^ LOW[x])) >> (5-x))
    r = 5*y
    return ((v << r) & FULL) | (v >> (25-r))
def points(w):
    while w:
        b = w & -w
        yield b.bit_length()-1
        w ^= b
def restricted(w):
    D = [1]+[0]*min(15,w.bit_count())
    for i,p in enumerate(points(w),1):
        for j in range(min(i,len(D)-1),0,-1):
            D[j] |= shift(D[j-1],p)
    return tuple(D)
LINE = [[sum(1<<p for p in range(25) if (a*(p%5)+b*(p//5))%5==h)
         for h in range(5)] for a,b in [(0,1)]+[(1,b) for b in range(5)]]
def minproj(w):
    return min(sum(bool(w & l) for l in L) for L in LINE)
def patterns(ms,idx):
    def gen(k,r,x,y,pre):
        if k==len(ms)-1:
            if 0<=r<=ms[k] and (x+r*(idx[k]%3))%3==0 and (y+r*(idx[k]//3))%3==0:
                yield (*pre,r)
            return
        for j in range(max(0,r-sum(ms[k+1:])),min(r,ms[k])+1):
            yield from gen(k+1,r-j,x+j*(idx[k]%3),y+j*(idx[k]//3),(*pre,j))
    yield from gen(0,15,0,0,())
'''
(work/"lib.py").write_text(lib)
exec(lib)

# Images of five-bit chunks under all 12,000 affine permutations of F_5^2.
perms = np.array([[(a*(p%5)+b*(p//5)+u)%5+5*((c*(p%5)+d*(p//5)+v)%5)
                    for p in range(25)]
                   for a,b,c,d in it.product(range(5),repeat=4) if (a*d-b*c)%5
                   for u,v in it.product(range(5),repeat=2)], dtype=np.uint8)
assert perms.shape == (12000,25)
lut = np.zeros((5,32,12000),dtype=np.uint32)
for k in range(5):
    for w in range(1,32):
        b=w & -w
        lut[k,w]=lut[k,w^b] | (np.uint32(1) << perms[:,5*k+b.bit_length()-1].astype(np.uint32))
def orbit(w):
    return (lut[0,w&31] | lut[1,(w>>5)&31] | lut[2,(w>>10)&31] |
            lut[3,(w>>15)&31] | lut[4,w>>20])

# Extend representatives by every absent point; mark whole orbits, not just
# sorted cardinality signatures. Complements cover sizes 13 through 25.
seen = np.zeros(1<<25,dtype=np.bool_)
seen[0]=True
reps = [[0]]+[[] for _ in range(25)]
for m in range(1,13):
    for w in reps[m-1]:
        for p in points(FULL ^ w):
            v = w | (1<<p)
            if not seen[v]:
                image=orbit(v)
                seen[image]=True
                reps[m].append(int(image.min()))
    reps[25-m]=[FULL ^ w for w in reps[m]]
reps[25]=[FULL]
assert int(seen.sum()) == 1<<24
del seen
shapes={}
bounds={}
for m,R in enumerate(reps):
    assert sum(len(np.unique(orbit(w))) for w in R) == math.comb(25,m)
    shapes[m]=[(w,D) for w in R if not ((D:=restricted(w))[-1]&1 and m>=15)]
    if shapes[m]:
        bounds[m]=[(min(D[j].bit_count() for _,D in shapes[m]),
                    min(minproj(D[j]) for _,D in shapes[m]))
                   for j in range(min(15,m)+1)]
print("m : affine shape orbits, surviving the single-fiber 15-test")
print([(m,len(reps[m]),len(shapes[m])) for m in range(26)])
with (work/"data.pkl").open("wb") as f:
    pickle.dump((shapes,bounds),f)

# Kneser: for a proper sumset, its stabilizer is zero or one of six lines.
# In the corresponding quotient the sum of (summand size - 1) is <= 23 or <= 3.
for I in [(0,1),(0,1,2),(0,1,3)]:
    counts=[0,0,0]
    residual=[]
    for ms in it.combinations_with_replacement(range(1,26),len(I)):
        if sum(ms)!=29: continue
        if any(m not in bounds for m in ms):
            counts[0]+=1
            continue
        for J in patterns(ms,I):
            q=[bounds[m][j] for m,j in zip(ms,J)]
            if sum(s-1 for s,p in q)>=24 and sum(p-1 for s,p in q)>=4:
                counts[1]+=1
                break
        else:
            counts[2]+=1
            residual.append(ms)
    print("support",I,"single-fiber / Kneser / unresolved:",counts,"residual:",residual)
```

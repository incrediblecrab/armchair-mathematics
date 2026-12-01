```python
from math import comb
from functools import cache
from fractions import Fraction
import numpy as np, random
@cache
def w(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if not r:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(w(d+aug)):p[j+k]+=(-1)**d*c*b
    return tuple(p)
cats=[()]
ids={():0}
def new(rows):
    t=tuple(tuple(sorted((i,c) for i,c in row.items() if c)) for row in rows)
    if t not in ids:
        ids[t]=len(cats)
        cats.append(t)
    return ids[t]
@cache
def cone(i,q,A):
    if i==0:return new([{0:1}]) if A else 0
    rows=[{} for _ in range(len(cats[i])+1)]
    for j,row in enumerate(cats[i]+(((i,1),),)):
        for t,c in row:
            rows[j][t]=rows[j].get(t,0)+q**j*c
            if (j or A) and j+1<len(rows):
                b=cone(t,q,A)
                rows[j+1][b]=rows[j+1].get(b,0)+c
    return new(rows)
@cache
def poly(i):
    B=[]
    for j,row in enumerate(cats[i]):
        a=[0]*(j//2+1)
        for t,c in row:
            for k,x in enumerate(poly(t)[1]):a[k]+=c*x
        B.append(a)
    return top(B),top(B,1)
def test(p):
    if len(p)==3:return 1-4*(p[0]*p[2]/p[1]**2)
    s=Fraction(p[0],p[1])
    roots=np.roots([float(c*s**j/p[0]) for j,c in reversed(list(enumerate(p)))])
    if max(abs(roots.imag))>1.e-6:return -1
    return min(abs(np.diff(np.sort(roots)))/(1+abs(np.sort(roots)[:-1])))
random.seed(819)
for r in (5,6,7,8,9,10,12):
    best=(2,)
    for _ in range(220):
        i=cone(0,1,1); d=[1]
        Q=random.choice((2,4,16,256))
        for k in range(1,r):
            if random.random()<.14 and Q<=256:Q=Q**2
            q=random.choice([1,Q,Q,Q])
            A=1 if q==1 else random.randrange(2)
            d.append((q,A))
            i=cone(i,q,A)
        p=poly(i)[0]
        val=test(p)
        if val<best[0]:best=(val,d)
        if val<0:print("candidate",r,best,p);quit()
    print(r,best,flush=True)
    cats[:]=[()];ids.clear();ids[()]=0;cone.cache_clear();poly.cache_clear()
```


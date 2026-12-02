```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd
import random
import numpy as np
import sympy as S
from scipy.optimize import linprog

# Finite tripartite graphs: vertices (i,g), i=0,1,2, g in (Z/2)^d.
# Across pair 01,12,20, join g to h iff g XOR h belongs to its mask.
# Each character gives an exact signed 3-by-3 quotient.
rows = []
def add(label, v):
    v = tuple(map(F,v))
    if any(v[1:]) or v[0] < 0: rows.append((label,v))

def pt(y):
    u = (1+y)**2
    add(('point',y), [u/9-int(y>=0)]+[u*(y-2)*y**j for j in range(4)])

def tr(label,m):
    def B(j): return m[j+2]+2*m[j+3]+m[j+4]
    add(label,[4-B(0)/9]+[2*B(j)-B(j+1) for j in range(4)])

def solve(label):
    D=np.array([[float(z) for z in v] for _,v in rows])
    D/=np.maximum(np.abs(D[:,1:]).max(axis=1),1)[:,None]
    lp=linprog([0]*4,A_ub=-D[:,1:],b_ub=D[:,0],bounds=[(None,None)]*4)
    print(label,len(rows),lp.message,flush=True)
    if lp.success:
        print('parameters',lp.x,flush=True)
        return True
    assert lp.status==2
    dual=linprog(D[:,0],A_eq=np.vstack((np.ones(len(rows)),D[:,1:].T)),
                 b_eq=[1,0,0,0,0],bounds=(0,None))
    ids=np.flatnonzero(dual.x>1e-10)
    M=S.Matrix([[1]*len(ids)]+[[rows[i][1][j] for i in ids] for j in range(1,5)])
    vs=list(next(iter(S.linsolve((M,S.Matrix([1,0,0,0,0]))))))
    c=sum(v*rows[i][1][0] for i,v in zip(ids,vs))
    assert all(v>0 for v in vs) and c<0
    print('EXACT obstruction')
    for i,v in zip(ids,vs):
        print(rows[i][0], 'row', tuple(map(str,rows[i][1])), 'weight', v)
    print('weighted constant',c,flush=True)
    return False

for y in sorted({F(i,d) for d in (1,2,3,4,6,8,12,24,60)
                 for i in range(-3*d//2,2*d+1) if 2*i>=-3*d}):
    pt(y)
add('left slope at 2',[-F(2,3)]+[-9*2**j for j in range(4)])
tr('K_1,1', [F(3,2)**k*(1+(-1)**k) for k in range(9)])

def walsh(mask,r):
    return tuple(sum(1-2*((s&g).bit_count()%2) for g in range(r) if mask>>g&1)
                 for s in range(r))

def tensor(r,sp):
    return [F((2**k+2*(-1)**k)*sum(z**k for z in sp),r**k) for k in range(9)]

seen=set()
ok=True
for r in (2,4,8,16):
    for mask in range(1,1<<r,2):   # all three masks identical and containing 0
        sp=tuple(sorted(walsh(mask,r)))
        if (r,sp) in seen: continue
        seen.add((r,sp))
        tr(('same mask',r,mask,sp),tensor(r,sp))
    ok=solve(('identical masks',r))
    if not ok: break

def triple(r,masks,ws):
    total=[0]*9
    for a,b,c in zip(*(ws[m] for m in masks)):
        U,V=a*a+b*b+c*c,2*a*b*c
        t=[3,0,2*U]
        for k in range(3,9): t.append(U*t[k-2]+V*t[k-3])
        total=[x+y for x,y in zip(total,t)]
    return tuple(F(x,r**k) for k,x in enumerate(total))

rng=random.Random(30144)
seen2=set()
if ok:
    for r in (2,4,8,16):
        if r<=4:
            pool=list(range(1,1<<r,2))
            tests=combinations_with_replacement(pool,3)
        else:
            pool=sorted({1|sum((1<<g) for g in range(1,r) if rng.random()<q)
                         for q in (.5,.65,.75,.85,.95,1) for _ in range(1000)})
            tests=(tuple(rng.choices(pool,k=3)) for _ in range(12000))
        ws={m:walsh(m,r) for m in pool}
        for masks in tests:
            m=triple(r,masks,ws)
            if m not in seen2:
                seen2.add(m)
                tr(('three masks',r,tuple(masks)),m)
        ok=solve(('different masks',r))
        if not ok: break

if ok:
    # Two equal latent communities within each color. Same-community
    # edge probability 1, cross-community probability 2q-1.
    for i in range(30,60):
        q=F(i,60)
        m=[(2**k+2*(-1)**k)*(q**k+(1-q)**k) for k in range(9)]
        m[2]=6*q
        tr(('two-community thinning',q),m)
    solve('assortative thinning')
```

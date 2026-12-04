```python
from functools import lru_cache
from itertools import product
from math import comb
from collections import Counter
import numpy as np

K = 50
X = list(product(range(3), repeat=2))
def perm(a,b,c):
    return tuple(3*((x+a)%3)+(y+b*x+c)%3 for x,y in X)
G = {perm(a,b,c) for a,b,c in product(range(3),repeat=3)}
reps = [perm(*v) for v in [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,0),(1,2,0)]]
assert len(G)==27 and all(all(p[p[p[i]]]==i for i in range(9)) for p in G)

def cycles(p):
    C, seen = [], set()
    for i in range(9):
        if i not in seen:
            s = []
            while i not in seen:
                s.append(i); seen.add(i); i=p[i]
            C.append(tuple(s))
    return C

def adj(d,o):
    return tuple(sum(1<<j for j,(xx,yy) in enumerate(X)
                     if ((xx==x and (yy-y)%3 in d) or (xx-x)%3 in o))
                 for x,y in X)

def connected(A):
    left=1
    while True:
        right=0
        for i,s in enumerate(A):
            if (left>>i)&1: right |= s
        nxt=sum(1<<i for i,s in enumerate(A) if s&right)
        if nxt==left: return left==right==511
        left=nxt

# A cyclic shift of right y commutes with G; negating both x coordinates
# negates (a,b) in the abelianization and fixes c on the center.
families=Counter()
for mask in range(1,32):
    d={i for i in range(3) if mask>>i&1}
    o={j for j in (1,2) if mask>>(2+j)&1}
    if connected(adj(d,o)):
        dc=set(range(len(d))); oc=set(range(1,len(o)+1))
        assert any({(v+s)%3 for v in d}==dc for s in range(3))
        assert any({(e*v)%3 for v in o}==oc for e in (1,2))
        families[len(d),len(o)]+=1
print("connected masks by (#diagonal,#off-diagonal):", sorted(families.items()), flush=True)

@lru_cache(None)
def quotient_data(g):
    C=cycles(g)
    ix={i:j for j,c in enumerate(C) for i in c}
    aut=set()
    for p in G:
        images=[{ix[p[i]] for i in c} for c in C]
        if all(len(s)==1 for s in images):
            aut.add(tuple(next(iter(s)) for s in images))
    return C,ix,tuple(aut)

def hall(A):
    # For each attainable neighbor union B use the largest left set
    # mapping into B. This is equivalent to all weighted Hall inequalities.
    unions={0}
    for s in A:
        unions |= {u|s for u in unions}
    full=(1<<len(A))-1
    return [(sum(1<<i for i,s in enumerate(A) if (s&b)==s),b)
            for b in sorted(unions-{0,full},key=lambda v:(v.bit_count(),v))]

@lru_cache(None)
def margins(g,m):
    C,_,aut=quotient_data(g)
    w=tuple(map(len,C)); rows=[]
    def visit(i,left,row):
        if i==len(w)-1:
            if left%w[i]==0: rows.append(row+(left,))
        else:
            for t in range(0,left+1,w[i]):
                visit(i+1,left-t,row+(t,))
    visit(0,m,())
    remaining=set(rows); lrows=[]; mult=[]
    while remaining:
        r=remaining.pop()
        orbit={tuple(r[i] for i in p) for p in aut}
        remaining.difference_update(orbit)
        lrows.append(r); mult.append(len(orbit))
    assert sum(mult)==len(rows)
    return (np.asarray(rows,dtype=np.int16).reshape((-1,len(w))),
            np.asarray(lrows,dtype=np.int16).reshape((-1,len(w))),mult)

def fixed(g,m,H):
    R,L,mult=margins(g,m)
    if not len(R): return 0
    if not H: return len(R)**2
    allbits=(1<<len(R))-1
    choices=[]
    for a,b in H:
        la=L[:,[i for i in range(L.shape[1]) if a>>i&1]].sum(axis=1)
        rb=R[:,[i for i in range(R.shape[1]) if b>>i&1]].sum(axis=1)
        threshold={int(t):int.from_bytes(np.packbits(rb>=t,bitorder="little").tobytes(),"little")
                   for t in np.unique(la)}
        choices.append([threshold[int(t)] for t in la])
    total=0
    for n,tests in zip(mult,zip(*choices)):
        bits=allbits
        for test in tests:
            bits &= test
            if not bits: break
        total+=n*bits.bit_count()
    return total

def diffs(v):
    col=[]
    while v:
        col.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return col

def conv(a,b):
    return [sum(a[i]*b[k-i] for i in range(max(0,k+1-len(b)),min(k+1,len(a))))
            for k in range(min(K+1,len(a)+len(b)-1))]

def trace(A,g):
    C,ix,_=quotient_data(g)
    B=[]
    for c in C:
        B.append(sum(1<<j for j in {ix[v] for u in c for v in range(9) if A[u]>>v&1}))
    H=hall(B)
    if g==reps[0]:
        f=[fixed(g,m,H) for m in range(10)]
        h=conv(f,[(-1)**i*comb(17,i) for i in range(18)])[:10]
        assert h[9]==0 and h[8]==1
        F=[sum(h[i]*comb(k-i+16,16) for i in range(min(8,k)+1)) for k in range(K+1)]
        assert F[:10]==f
    else:
        deg=2*len(C)-2
        F=[0]*(K+1)
        # Orbit-averaged vertices have denominator dividing 3; on each
        # residue class the fixed count is a polynomial of degree <= deg.
        for r in range(3):
            vals=[fixed(g,3*n+r,H) for n in range(deg+2)]
            coeff=diffs(vals)
            assert coeff[-1]==0
            for n,k in enumerate(range(r,K+1,3)):
                F[k]=sum(comb(n,j)*v for j,v in enumerate(coeff) if j<=n)
    det=[1]
    for c in C:
        step=3*len(c)
        for _ in range(2):
            det=conv(det,[1]+[0]*(step-1)+[-1])
    det=conv(det,[int(i%3==0) for i in range(K+1)])
    T=conv(F,det)
    assert not any(T[43:])
    return F,T

for (d,o),weight in sorted(families.items()):
    A=adj(set(range(d)),set(range(1,o+1)))
    FT=[trace(A,g) for g in reps]
    vals=[]
    for k in range(K+1):
        a,z,*b=[T[k] for F,T in FT]
        s=sum(b)
        linear=[a+2*z+6*s]+[a+2*z-3*s+9*v for v in b for _ in range(2)]
        assert all(v%27==0 for v in linear) and (a-z)%9==0
        vals.append([v//27 for v in linear]+[(a-z)//9]*2)
    assert vals[42]==[1]+[0]*10
    neg=[(k,i,v) for k,row in enumerate(vals) for i,v in enumerate(row) if v<0]
    low=min((vals[k][i],k,i) for k in range(4,40) for i in range(9))
    print("case", (d,o), "masks",weight,"edges",sum(s.bit_count() for s in A),
          "minLinear(k=4..39),k,i",low,
          "minNonlinear(k=4..39)", min(row[9] for row in vals[4:40]),
          "negative",neg[:8],"zeros(k=0..42,all irreps)",sum(row.count(0) for row in vals[:43]),
          "\n  F(1),F(4),T(4),mult(4):", [F[1] for F,T in FT],
          [F[4] for F,T in FT],[T[4] for F,T in FT],vals[4],flush=True)
```

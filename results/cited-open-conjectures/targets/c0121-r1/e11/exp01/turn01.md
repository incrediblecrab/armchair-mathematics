```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="a11-connectors-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from functools import cache, lru_cache
from collections import defaultdict, Counter
from itertools import product
from math import comb
from fractions import Fraction

BITS = 192
Z = 1 << BITS
MASK = Z - 1
B = 128
ONE = {0:1}
I = (1,3,5)
L0 = ((0,2),(2,4),(2,7),(4,6),(4,7))
# Local right labels r correspond to global vertices -r mod 14.
R0 = ((0,6),(1,6),(2,4),(2,6),(4,6))
E0 = ((0,0,1),(1,1,1),(2,2,2)) # endpoint indices into I
PS = ((0,1),(1,0))
QS = ((1,2),(2,1))
BL = (-1,1,-1,-2,0)
BR = (-2,-1,-2,1,-1)

def key(v):
    assert all(-64 <= x < 64 for x in v)
    return sum(x*B**i for i,x in enumerate(v))
def unpack(k):
    out=[]
    for i in range(5):
        d=(k+64)%128-64
        out.append(d); k=(k-d)//128
    assert k==0
    return tuple(out)
def zmul(a,b):
    if a is ONE: return b
    if b is ONE: return a
    c=defaultdict(int)
    for k,v in a.items():
        for l,w in b.items():
            c[k+l]+=v*w
    return dict(c)
def digits(x):
    v=[]
    while x:
        v.append(x&MASK); x >>= BITS
    return tuple(v)
def at1(p):
    return sum(sum(digits(x)) for x in p.values())

class Half:
    def __init__(self,T,right):
        idx={e:B**j for j,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7): return {0:Z}
            if j==i+1: return ONE
            if (i,j) in idx: return {idx[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((i,j,c,d))
            f=zmul(arc(w,x),arc(y,z)).copy()
            for k,v in zmul(arc(w,z),arc(x,y)).items(): f[k]=f.get(k,0)+v
            return {k-idx[c,d]:v for k,v in f.items()}
        self.arc=arc
        self.factors=tuple(arc(0,i) for i in I)+tuple(arc(i,7) for i in I)
        self.local=zmul(arc(3,5),arc(5,7)) if right else ONE
        self.right=right
        @lru_cache(maxsize=256)
        def expan(pows,local):
            if not any(pows): return self.local if local else ONE
            j=max((j for j in range(6) if pows[j]),key=lambda j:(len(self.factors[j]),pows[j]))
            low=list(pows); low[j]-=1
            return zmul(expan(tuple(low),local),self.factors[j])
        self.expand=expan
    def poly(self,d,s,locals_on):
        rem=tuple(x-y for x,y in zip(d,s))
        return self.expand(rem+s if self.right else s+rem,locals_on)

def edges(p,q,a,b,base=True):
    return (E0 if base else ())+tuple((*e,w) for e,w in ((p,a),(q,b)) if w)
def alloc(E):
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    out=[]
    for k in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (l,r,w),x in zip(E,k):
            s[l]+=x;t[r]+=x;m*=comb(w,x)
        out.append((tuple(s),tuple(t),m))
    return dl,dr,out
def bound(L,R,E,local):
    n=at1(R.local) if local else 1
    for i,j,w in E:
        n *= (at1(L.factors[i])*at1(R.factors[3+j])+
              at1(L.factors[3+i])*at1(R.factors[j]))**w
    assert n<Z, ("Increase coefficient radix",n)
    return n
def tables(L,R,E,local=True):
    bound(L,R,E,local)
    dl,dr,A=alloc(E)
    F={s:L.poly(dl,s,False) for s in sorted({s for s,t,m in A})}
    G={t:R.poly(dr,t,local) for t in sorted({t for s,t,m in A})}
    return F,G,A
def row(F,G,A,k,l):
    return sum(m*F[s].get(k,0)*G[t].get(l,0) for s,t,m in A)
def target_keys(L,R,E):
    F,G,A=tables(L,R,E,False)
    bl,br=key(BL),key(BR)
    return {(bl+k,br+l) for s,t,m in A for k in F[s] for l in G[t]}
def check(x):
    v=digits(x)
    h=next(i for i,c in enumerate(v) if c)
    v=v[h:]
    lc=all(b*b>=a*c for a,b,c in zip(v,v[1:],v[2:]))
    u=v.index(max(v))
    um=all(a<=b for a,b in zip(v[:u],v[1:u+1])) and all(a>=b for a,b in zip(v[u:],v[u+1:]))
    return h,v,lc,um
def small(L,R,p,q,a,b):
    targets=target_keys(L,R,edges(p,q,a,b,False))
    F,G,A=tables(L,R,edges(p,q,a,b))
    best=None; n=0
    for k,l in sorted(targets):
        h,v,lc,um=check(row(F,G,A,k,l))
        assert lc and um, ("FAIL",p,q,a,b,unpack(k),unpack(l),h-4-a-b,v)
        for i in range(1,len(v)-1):
            n+=1
            ratio=Fraction(v[i]**2,v[i-1]*v[i+1])
            if best is None or ratio<best[0]: best=ratio,unpack(k),unpack(l),h-4-a-b,v
    return len(targets),n,best
'''
(work/"calc.py").write_text(src)
sys.path.insert(0,str(work))
from calc import *
L,R=Half(L0,False),Half(R0,True)
F,G,A=tables(L,R,E0)
k,l=key(BL),key(BR)
terms=[(s,t,m,digits(m*F[s][k]*G[t][l])[4:]) for s,t,m in A if k in F[s] and l in G[t]]
print("Baseline contributions (left counts, right counts, multiplicity, coefficients starting q=0):",terms)
h,v,lc,um=check(row(F,G,A,k,l))
assert (h-4,v,lc,um)==(0,(52,12,1),True,True)
for p,q in product(PS,QS):
    print("P,Q (global):",(I[p[0]],14-I[p[1]]),(I[q[0]],14-I[q[1]]),
          "a=b=1 translated rows, interior triples, tightest witness:",small(L,R,p,q,1,1),flush=True)
```

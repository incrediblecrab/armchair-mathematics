```python
from functools import cache
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp

T=((0,2),(2,4),(4,6),(6,8),(8,10),(0,10),(0,4),(4,8),(0,8))
F=((3,5),(7,9),(1,11),(1,5),(5,9),(1,9))
E=T+((0,1),)
def edge(a,b): return tuple(sorted((a,b)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
assert not any(cross(e,f) for e,f in combinations(F,2))
zero=(0,)*10
known={edge(i,(i+1)%12):zero for i in range(12)}
known.update({e:tuple(int(i==j) for i in range(10)) for j,e in enumerate(E)})
@cache
def p(e):
    if e in known: return {known[e]:1}
    i,j=e
    c,d=next(t for t in T if cross(e,t))
    den=known[c,d]
    R=Counter()
    for u,v in ((c,d),(d,c)):
        for a,x in p(edge(i,u)).items():
            for b,y in p(edge(j,v)).items():
                R[tuple(h+k-l for h,k,l in zip(a,b,den))]+=x*y
    return dict(R)
S=[p(f) for f in F]
assert all({sum(a[:9]) for a in s}=={-1} for s in S)

B=sp.zeros(10)
for u,v,w in combinations(range(12),3):
    sides=((u,v),(v,w),(u,w))
    if all(e in known for e in sides):
        for e,f in zip(sides,sides[1:]+sides[:1]):
            if e in E and f in E:
                j,k=E.index(e),E.index(f)
                B[j,k]+=1; B[k,j]-=1
D=B[:,:9]
rr=list(D.T.rref()[1])
inv=D[rr,:].inv()
print("old kernel",list(B[:9,:9].nullspace()[0]),"z row",list(D[9,:]))
for f,s in zip(F,S):
    ref=sp.Matrix(next(iter(s)))
    hs=[]
    for a in s:
        delta=sp.Matrix(a)-ref
        h=inv*delta[rr,:]
        assert D*h==delta and all(v.is_Integer for v in h)
        hs.append(tuple(map(int,h)))
    low=tuple(map(min,zip(*hs)))
    assert all(v-w in (0,1) for h in hs for v,w in zip(h,low))
    print("factor",f,"base",tuple(ref+D*sp.Matrix(low)),"sets",
          sorted(''.join(str(i) for i,(v,w) in enumerate(zip(h,low)) if v>w) or '-' for h in hs))

bits=5; mask=31
mins=[tuple(map(min,zip(*s))) for s in S]
def pack(a):
    t=0
    for v in a: t=(t<<bits)+v
    return t
def unpack(t):
    return tuple((t>>(bits*i))&mask for i in reversed(range(10)))
K=[[(pack(tuple(v-w for v,w in zip(a,m))),c) for a,c in s.items()] for s,m in zip(S,mins)]
assert all(8*(v-w)<=mask for s,m in zip(S,mins) for a in s for v,w in zip(a,m))
assert all(sum(s.values())<=7 for s in S) and 7**16<2**63
def mul(A,j):
    k,v=A
    newk=np.concatenate([k+t for t,c in K[j]])
    newv=np.concatenate([v*c for t,c in K[j]])
    perm=newk.argsort(kind='stable')
    newk=newk[perm]
    start=np.r_[0,np.flatnonzero(newk[1:]!=newk[:-1])+1]
    return newk[start],np.add.reduceat(newv[perm],start)
H={}; best={}; tuples=Counter()
def scan(A,P,d):
    k,v=A; hi=k>>bits
    start=np.r_[0,np.flatnonzero(hi[1:]!=hi[:-1])+1,len(k)]
    lens=np.diff(start)
    hist=np.bincount(lens)
    H.setdefault(d,Counter()).update({i:int(n) for i,n in enumerate(hist) if n})
    tuples[d]+=1
    def witness(i):
        h=int(hi[i])
        l=int(hi.searchsorted(h)); r=int(hi.searchsorted(h,side='right'))
        a0=tuple(sum(n*m[j] for n,m in zip(P,mins)) for j in range(10))
        a=tuple(x+y for x,y in zip(unpack(h<<bits),a0))
        q0=int(k[l]&mask); q1=int(k[r-1]&mask)
        row=[0]*(q1-q0+1)
        for t in range(l,r): row[int(k[t]&mask)-q0]=int(v[t])
        return (tuple(P),a[:9],q0+a0[-1],tuple(row))
    gaps=np.flatnonzero((hi[1:]==hi[:-1]) & (k[1:]!=k[:-1]+1))
    if len(gaps): raise SystemExit(("gap",witness(int(gaps[0]))))
    idx=np.flatnonzero(hi[2:]==hi[:-2])+1
    if len(idx):
        ns=v[idx]**2; ds=v[idx-1]*v[idx+1]
        bad=np.flatnonzero(ns<ds)
        if len(bad): raise SystemExit(("LC",witness(int(idx[bad[0]]))))
        for i,n,s in zip(idx,ns,ds):
            n=int(n); s=int(s)
            b=best.get(d)
            if b is None or n*b[1]<s*b[0]:
                best[d]=(n,s,witness(int(i)),int(k[i]&mask)+sum(x*m[-1] for x,m in zip(P,mins)))
A=(np.array([0],dtype=np.int64),np.array([1],dtype=np.int64))
for j in range(3): A=mul(A,j)
P=[1,1,1,0,0,0]
def visit(A,lo,left,d):
    if not left: return scan(A,P,d)
    for j in range(lo,6):
        P[j]+=1
        visit(mul(A,j),j,left-1,d)
        P[j]-=1
for d in range(3,9):
    visit(A,0,d-3,d)
    b=best.get(d)
    print("degree",d,"tuples",tuples[d],"width histogram",sorted(H[d].items()),
          "least ratio, witness, center", (Fraction(b[0],b[1]),*b[2:]) if b else None,flush=True)
```

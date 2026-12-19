```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="a10_zslice_"))
src = r'''
from functools import cache
from fractions import Fraction
from itertools import groupby
from collections import Counter
import sympy as sp

T = ((0,2),(2,4),(4,6),(6,8),(8,10),(0,10),(0,4),(4,8),(0,8))
F = ((3,5),(7,9),(1,11),(1,5),(5,9),(1,9))
X = sp.symbols("a b c d e f g h i z")
def edge(i,j): return tuple(sorted((i,j)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
assert not any(cross(e,f) for e in F for f in F)
known = {edge(i,(i+1)%12):sp.Integer(1) for i in range(12)}
known.update(zip(T,X)); known[0,1]=X[-1]
@cache
def p(e):
    if e in known: return known[e]
    i,j=e
    c,d=next(f for f in T if cross(e,f))
    return sp.expand((p(edge(i,c))*p(edge(j,d))+p(edge(i,d))*p(edge(j,c)))/known[c,d])
def terms(e):
    out={}
    for t in sp.Add.make_args(p(e)):
        pw=t.as_powers_dict()
        a=tuple(int(pw[x]) for x in X)
        v=t/sp.prod(x**k for x,k in zip(X,a))
        assert v.is_Integer and v>0
        out[a]=int(v)
    return out
S=[terms(e) for e in F]
assert all(len({sum(v[:-1]) for v in s})==1 for s in S)
BITS=7
MASK=(1<<BITS)-1
mins=[tuple(map(min,zip(*s))) for s in S]
def pack(v):
    k=0
    for a in v: k=(k<<BITS)+a
    return k
def unpack(k):
    return tuple((k>>(BITS*j))&MASK for j in reversed(range(10)))
K=[[(pack(tuple(a-b for a,b in zip(u,m))),w) for u,w in s.items()] for s,m in zip(S,mins)]
def mul(A,j):
    R={}
    for sh,v in K[j]:
        for k,w in A.items():
            n=k+sh
            R[n]=R.get(n,0)+w*v
    return R
def inspect(A,P):
    offset=tuple(sum(n*m[i] for n,m in zip(P,mins)) for i in range(10))
    hist=Counter()
    best=None
    for hi,ks in groupby(sorted(A),key=lambda k:k>>BITS):
        ks=list(ks)
        q0=ks[0]&MASK; q1=ks[-1]&MASK
        hist[q1-q0+1]+=1
        if q1==q0: continue
        row=[A.get((hi<<BITS)+q,0) for q in range(q0,q1+1)]
        def witness():
            alpha=tuple(a+b for a,b in zip(unpack(hi<<BITS)[:-1],offset[:-1]))
            return (tuple(P),alpha,q0+offset[-1],tuple(row))
        if 0 in row: raise ArithmeticError(("internal zero",witness()))
        for j in range(1,len(row)-1):
            n=row[j]**2; d=row[j-1]*row[j+1]
            if n<d: raise ArithmeticError(("LC",j+q0+offset[-1],witness()))
            if best is None or n*best[1]<best[0]*d:
                best=(n,d,(j+q0+offset[-1],witness()))
    return hist,best
def search(lo,limit):
    assert limit*max(max(v[i]-m[i] for i in range(10)) for s,m in zip(S,mins) for v in s)<=MASK
    P=[1,1,1,0,0,0]
    A={0:1}
    for i in range(3): A=mul(A,i)
    H={}; B={}; N=Counter()
    def visit(A,start,t):
        if t>=lo:
            h,b=inspect(A,P)
            H.setdefault(t,Counter()).update(h); N[t]+=1
            if b and (t not in B or b[0]*B[t][1]<B[t][0]*b[1]): B[t]=b
        if t<limit:
            for j in range(start,6):
                P[j]+=1
                visit(mul(A,j),j,t+1)
                P[j]-=1
    visit(A,0,3)
    for t,h in H.items():
        b=B.get(t)
        print("degree",t,"tuples",N[t],"hist(length:rows)",sorted(h.items()),"minimum",
              (Fraction(b[0],b[1]),b[2]) if b else None,flush=True)
'''
(work/"experiment.py").write_text(src)
print("helper:",work/"experiment.py",flush=True)
exec(src)
for e,s in zip(F,S):
    print(e,"terms",len(s),"old total degrees",sorted({sum(v[:-1]) for v in s}),"Ptolemy",p(e))
search(3,6)
```

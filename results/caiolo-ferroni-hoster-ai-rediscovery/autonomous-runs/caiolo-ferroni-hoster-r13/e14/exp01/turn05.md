```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from collections import Counter
import numpy as np

# Each entry repeats a position d_i-1 times. Construct a partition
# (hence laminar) primal matroid realizing that exact prefix. A component
# finishing at i has capacity d_i-1 and dual rank 1 plus the number of
# singleton steps assigned to it. The final component is U_{1,s}.
witnesses = [
 ((4,5,5,6),(1,1,1,4)), ((3,6,7,7),(1,1,3,6)),
 ((3,4,7,8),(1,4,7,7)), ((4,4,8,9),(1,1,4,7)),
 ((4,5,5,9),(1,1,4,8)), ((4,5,9,10),(1,1,1,4)),
 ((3,7,11,12),(1,1,4,7)), ((4,4,8,12),(1,1,4,11)),
 ((5,8,11,14),(1,3,8,13)), ((4,5,9,14),(1,1,9,13)),
 ((7,11,15,16),(1,1,4,7)), ((4,8,12,16),(1,1,4,15)),
 ((4,8,13,17),(1,1,8,8)), ((4,9,13,18),(1,1,13,17)),
 ((4,9,14,19),(1,1,9,13)), ((4,8,12,20),(1,1,8,19)),
 ((5,10,15,21),(1,1,15,19)), ((4,9,13,22),(1,1,17,21))
]

def cores(r, positions):
    cap = Counter(positions)
    stops = sorted(cap)
    for mode in range(5):
        ranks = {p:1 for p in stops}
        for j in range(1,r):
            if j in cap: continue
            available = [p for p in stops if p>j]+[r]
            i = [0, -1, min(1,len(available)-1), j%len(available),
                 (j//2)%len(available)][mode]
            if available[i]!=r: ranks[available[i]]+=1
        yield tuple(sorted((ranks[p]+cap[p],ranks[p]) for p in stops))

# Compute H* from D^{-1}A (Propositions 4.6-4.7).
# Represent a bottom interval by a Boolean rank b and its saturated
# uniform components X=(size,dual rank). Every unsaturated flat is Boolean.
@lru_cache(maxsize=18000)
def orbits(X,b,limit):
    if not X:
        return tuple(((),j,j,comb(b,j)) for j in range(min(b,limit)+1))
    (n,a),rest=X[-1],X[:-1]
    out=Counter()
    for Y,j,k,mult in orbits(rest,b,limit):
        for v in range(min(a-1,limit-k)+1):
            out[Y,j+v,k+v]+=mult*comb(n,v)
        if k+a<=limit:
            if a==1: out[Y,j+1,k+1]+=mult
            else: out[Y+((n,a),),j,k+a]+=mult
    return tuple((*key,mult) for key,mult in out.items())

def add_interval(delta,F,gap,mult,width):
    u=mult if gap%2 else -mult
    for i,c in enumerate(F):
        v=u*c
        delta[i]+=v
        delta[i+width]-=v

def integrate(delta):
    a=0
    out=[]
    for v in delta[:-1]:
        a+=v
        out.append(a)
    assert a+delta[-1]==0
    return tuple(out)

@lru_cache(maxsize=65000)
def aug(X,b):
    k=sum(a for n,a in X)+b
    if not k: return (1,)
    delta=[0]*(k+2)
    for Y,j,l,mult in orbits(X,b,k-1):
        gap=k-l
        add_interval(delta,aug(Y,j),gap,mult,gap+1)
    return integrate(delta)

def sliceH(r,flats,J,extra):
    delta=[0]*(r+1)
    for Y,j,k,mult in flats:
        gap=r-k-J
        if gap<=0: continue
        if extra is None: F=aug(Y,j+J)
        elif J==1: F=aug(Y,j+1)
        else: F=aug(tuple(sorted(Y+(extra,))),j)
        add_interval(delta,F,gap,mult,gap)
    return integrate(delta)

def gamma(c):
    R=len(c)-1
    assert c==c[::-1]
    g=[]
    for i in range(R//2+1):
        g.append(c[i]-sum(x*comb(R-2*j,i-j) for j,x in enumerate(g)))
    return g

def families(r,X):
    R=r-1
    flats=orbits(X,0,R)
    # When s>=r+1 the large component cannot saturate in a proper
    # flat. A[j] is the exact coefficient of binom(s,j) in H*(x).
    A=[sliceH(r,flats,j,None) for j in range(r)]
    small=[]
    smin=max(2,r+1-sum(a for n,a in X))
    for s in range(smin,r+1):
        full=sliceH(r,flats,s-1,(s,s-1))
        c=[u+sum(comb(s,j)*A[j][i] for j in range(s-1))
           for i,u in enumerate(full)]
        small.append((s,gamma(c)))
    tail=[]
    for k in range(r):
        c=[sum(comb(r+1,j-k)*A[j][i] for j in range(k,r)) for i in range(r)]
        tail.append((k,gamma(c)))
    return small,tail

def dyadic(a,b):
    q=1
    while int(a*q)+1>=b*q: q*=2
    return Fraction(int(a*q)+1,q)

def certify(family):
    if not family: return ()
    h=len(family[0])-1
    lo=[0.]*(h-1); hi=[float('inf')]*(h-1)
    for c in family:
        if c[0]<=0 or c[-1]<=0: return None
        roots=np.roots(np.array(c[::-1],float))
        if max(abs(roots.imag))>1.e-9 or max(roots.real)>=0: return None
        rr=sorted(-roots.real)
        lo=[max(a,b) for a,b in zip(lo,rr)]
        hi=[min(a,b) for a,b in zip(hi,rr[1:])]
    if any(a>=b for a,b in zip(lo,hi)): return None
    t=tuple(dyadic(a,b) for a,b in zip(lo,hi))
    for j,p in enumerate(t,1):
        a,b=p.numerator,p.denominator
        e=[(-a)**i*b**(h-i) for i in range(h+1)]
        assert all((-1)**j*sum(x*y for x,y in zip(c,e))>0 for c in family)
    return t

for r,pair in enumerate(witnesses,7):
    blocks=sorted({X for P in pair for X in cores(r,P)})
    allc=[]; bad=[]; finite=tail=0
    for X in blocks:
        S,T=families(r,X)
        sc=[c for _,c in S]; tc=[c for _,c in T]
        finite+=len(sc); tail+=len(tc); allc+=sc+tc
        if certify(tc) is None: bad.append(('tail basis',X))
        if any(certify([c]) is None for c in sc): bad.append(('finite matroid',X))
    globalpts=certify(allc)
    print(r,'laminar cores',len(blocks),'finite matroids',finite,
          'tail coefficient polynomials',tail,'unresolved',bad[:2],
          'global separators',None if globalpts is None else ','.join(map(str,globalpts)),
          flush=True)
```

```python
from functools import lru_cache as cache
from itertools import combinations
from math import comb
from fractions import Fraction
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@cache(None)
def Q(d,a,q):
    if not 0<=a<=d:return 0
    if a==0 or a==d:return 1
    return Q(d-1,a-1,q)+q**a*Q(d-1,a,q)
@cache(None)
def pb(q,d,n,S):
    if not S:return 1
    k=S[-1]
    return sum(Q(d,a,q)*C(n,k-a)*pb(q,a,k-a,S[:-1]) for a in range(max(0,k-n),min(d,k)+1))
@cache(None)
def W(r):
    w=[{} for _ in range((r-1)//2+1)]
    for j,d in enumerate(w):
        for T in combinations(range(1,r-1),j):
            if any(b-a==1 for a,b in zip(T,T[1:])): continue
            S=tuple(i for i in range(1,r) if i not in T)
            for k in range(len(S)+1):
                for U in combinations(S,k):d[U]=d.get(U,0)+(-1)**(len(S)-k)
    return w
def gamma(r,f):return [sum(c*f(U) for U,c in d.items() if c) for d in W(r)]
def ratio(g):
    if len(g)==3:return float(Fraction(g[1]**2,4*g[0]*g[2]))
    if len(g)==4:
        a,b,c,d=g
        return float(Fraction(b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d,b*b*c*c))
for r in (5,6,7,8):
    best=(99,None)
    for d in range(2,10):
        for q in (2,11,101):
            for n in (r,*[max(r,int(q**(k/2))) for k in range(1,2*d+1)]):
                g=gamma(r,lambda S:pb(q,d,n,S))
                z=ratio(g)
                if z<best[0]: best=z,(q,d,n,g)
            pb.cache_clear()
    print("trunc",r,best,flush=True)
for q in (2,3,5,11,101,512,10007):
    for n in (4,q**3):
        g=gamma(7,lambda S:pb(q,6,n,S)+(q**6*C(n,4)*(pb(q,3,4,S[:-1])-pb(q,3,4,S)) if S and S[-1]==6 else 0))
        print("projective",q,n, [round(x/g[0],6) for x in g],ratio(g))
```


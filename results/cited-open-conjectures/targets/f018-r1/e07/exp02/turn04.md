```python
from math import comb
from functools import lru_cache
from collections import Counter, defaultdict

def C(n,i):
    return comb(n,i) if 0 <= i <= n else 0

@lru_cache(None)
def aj(m,t,S,D,j):
    if not (0 <= S-j <= m and 0 <= D <= 3):
        return 0
    return C(m,S-j)*sum(C(3-j,l)*C(j,D-l)*C(m-S+j+l,t)
                        for l in range(4-j))

# Strip a^-m b^-3 from Q_h. In coordinates
# U=ab, V=e/a, W=d/a, c, e, use exponents (t,s,3-N,q,ell).
# S=N-h; D=S-m-q. For v=2 the only nontrivial centers in
# directions a,b,d,e have ell=1 and endpoints at ell=0,2.
# After removing (1+X)^B (1+Y)^k from the coefficient extraction
# [X^s Y^h], the remaining polynomial has the following tiny table;
# n is N-B (which can differ at the endpoints of a d-row).
@lru_cache(maxsize=15000)
def table(m,t,S,D,ell,n):
    if n < 0:
        return ()
    out = Counter()
    for j in range(4-ell):
        vj = C(2,ell)*C(3-ell,j)*aj(m,t,S,D,j)
        if not vj:
            continue
        for p in range(ell,4-j):
            vjp = vj*C(3-ell-j,p-ell)
            for i in range(n-j-p+1):
                out[i+j,p] += vjp*C(n-j-p,i)
    return tuple((g,p,w) for (g,p),w in out.items() if w)

# Fix total table indices G,P for a pair, and intersection and union
# of the two subsets selected from each common binomial kernel.
# With I,J singletons, the two weights are central binomials at
# doubled distances |g'-g+2*delta_s|, |p'-p| from the center.
# They are nonincreasing in those distances. Nonnegative rectangular
# prefix sums therefore imply M^2>=LR, for all I,J simultaneously.
def compare(M,L,R,ds):
    groups = defaultdict(Counter)
    for arr,other,delta,sgn in ((M,M,0,1),(L,R,ds,-1)):
        for g,p,w in arr:
            for G,P,W in other:
                groups[g+G,p+P][abs(G-g+2*delta),abs(P-p)] += sgn*w*W
    for gp,co in groups.items():
        if not any(w<0 for w in co.values()):
            continue
        xs=sorted({x for x,y in co})
        ys=sorted({y for x,y in co})
        line=[0]*len(ys)
        for x in xs:
            acc=0
            for i,y in enumerate(ys):
                acc+=co.get((x,y),0)
                line[i]+=acc
                if line[i]<0:
                    return gp,(x,y),line[i]
    return None

for m in (24,30):
    for direct in ("04","13","46","06"):
        dt=int(direct=="13")
        dn=int(direct=="46")
        ds=int(direct!="06")
        limit=3+dn
        # N>=limit is a single case with B=N-limit; N<limit uses B=0.
        for n in range(limit+1):
            count=Counter()
            example=None
            for S in range((m+3 if n==limit else min(n,m+3))+1):
                for D in (range(1,3) if dn else range(4)):
                    for t in range(m+4):
                        L=table(m,t+dt,S+dn,D+dn,0,n+dn)
                        R=table(m,t-dt,S-dn,D-dn,2,n-dn)
                        if not L or not R:
                            continue
                        M=table(m,t,S,D,1,n)
                        count["index_tuples"]+=1
                        bad=compare(M,L,R,ds)
                        if bad is not None:
                            count["prefix_inconclusive"]+=1
                            if example is None:
                                example=(S,D,t,bad,L,M,R)
            print(m,direct,("N>=" if n==limit else "N=")+str(n),
                  dict(count),"first inconclusive",example,flush=True)
```

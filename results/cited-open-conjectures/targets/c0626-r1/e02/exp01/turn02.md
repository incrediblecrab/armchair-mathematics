```python
from itertools import product, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, factorial, comb, prod

# Enlarge the strict-construction search: vary the number d of markers,
# every uniform row type t, every cyclic tag, and the common unit marker
# tag c mod n. In particular, markers and fillers may now both have tag 1
# mod m; their compatibility mod n must be checked, not assumed.
def run(n, d):
    r, m = 2*n+1, 2*n-1
    M, L = n*m, 2*n*m-1
    F, k = M-d, r-d
    units = [s for s in range(m) if gcd(s,m)==1]
    def special(w,a,b):
        return w*((a*w+b)%n)+(d-w)*((a*w)%n)

    # For 1 <= w <= d the prefiller residue must lie in [1,d-1].
    # Y_i is the mod-m contribution of uniform axes for w=i mod n.
    catalog = defaultdict(list)
    for a,b in product(range(n),repeat=2):
        sp = [special(w,a,b) for w in range(d+1)]
        for c in range(1,n):
            if gcd(c,n)!=1:
                continue
            for h,u in product(range(m), repeat=2):
                allowed = [None]*n
                for w in range(1,d+1):
                    i = w % n
                    options = {(z-w*u-h*sp[w])%m for z in range(1,d)
                               if z%n==w*c%n}
                    if allowed[i] is not None:
                        options &= allowed[i]
                    if not options or (i==0 and 0 not in options):
                        break
                    allowed[i] = options
                else:
                    for Y in product(*allowed[1:]):
                        catalog[Y].append((a,b,c,h,u))

    # Scores are counts of indexed terms. -10000 means unreachable.
    bad = -10000
    @lru_cache(None)
    def special_dp(b, ax, mk, delta):
        # At fixed delta a marker j is retained iff b*alpha_j=delta.
        # Index of the result is sum(alpha_j) mod n.
        scores = [bad]*n
        scores[0] = 0
        gains = [(n-1)*int(ax and x==1)+int(mk and b*x%n==delta)
                 for x in range(n)]
        for _ in range(d):
            scores = [max(scores[(i-x)%n]+gains[x] for x in range(n))
                      for i in range(n)]
        return scores

    def fiber(a,b,c,h,u,T,V,s):
        # pi mod m is multiplication by s^{-1}. Mod n write pi as
        # sum alpha_i*x_i + beta*z. Enumerate the two small residual sums.
        scores = [bad]*n
        scores[0] = 0
        for t,v in zip(T,V):
            scores = [max(scores[(i-t*x)%n]+(n-1)*int(v==s and x==1)
                          for x in range(n)) for i in range(n)]
        ans = 0
        for beta,gamma,lam in product(range(n),repeat=3):
            delta = (c*beta-1-a*gamma-lam)%n
            score = (F*int(s==1 and beta==1) + scores[lam] +
                     special_dp(b,h==s,u==s,delta)[gamma])
            ans = max(ans,score)
        return ans

    best, witness, labeled = -1, None, 0
    for T in combinations_with_replacement(range(n), k):
        K = Counter(T)
        active = sorted(t for t in K if t)
        # For t!=0 only the sum H_t of its labels enters zero-freeness.
        # Count all labeled assignments represented by the compression.
        ways = factorial(k)//prod(factorial(x) for x in K.values())
        ways *= m**(k-len(active))
        for Hs in product(range(m),repeat=len(active)):
            H = dict(zip(active,Hs))
            Y = tuple(sum((t*i%n)*v for t,v in H.items())%m
                      for i in range(1,n))
            configs = catalog.get(Y)
            if not configs:
                continue
            labeled += ways*len(configs)
            for s in units:
                # Optimal label realization for this s: keep every possible
                # label equal to s, concentrating any discrepancy in one
                # row per type. Rows of a given type are interchangeable.
                V = []
                for t,count in sorted(K.items()):
                    V.extend([s]*(count-1))
                    V.append((H[t]-(count-1)*s)%m if t else s)
                uniform = (n-1)*V.count(s)
                for a,b,c,h,u in configs:
                    upper = (uniform + F*int(s==1) +
                             d*(n-1)*int(h==s) + d*int(u==s))
                    if upper <= best:
                        continue
                    size = fiber(a,b,c,h,u,T,V,s)
                    if size > best:
                        best, witness = size,(a,b,c,h,u,T,tuple(V),s)
    if witness is None:
        print((n,d),"no strict constructions",flush=True)
        return
    a,b,c,h,u,T,V,s = witness
    crt = lambda x,y: next(j for j in range(x,M,n) if j%m==y)
    tags = [crt(0,h)]*d + [crt(0,v) for v in V]
    indexed = 0
    for w in range(d+1):
        counts = ([((a*w+b)%n)]*w + [(a*w%n)]*(d-w) +
                  [(t*w)%n for t in T])
        j = (-w*crt(c,u)-sum(x*y for x,y in zip(counts,tags)))%M
        if j<=F:
            indexed += comb(d,w)*prod(comb(n-1,x) for x in counts)*comb(F,j)
    assert indexed==1 and r*(n-1)+d+F==L
    print((n,d),"labeled strict parameters",labeled,"max fiber",best,
          "of",L,"witness (a,b,c,h,u,T,V,s)",witness,
          "nonempty H-zero count",indexed-1,flush=True)

for n in (3,4,5):
    for d in range(n+1,2*n+2):
        run(n,d)
```

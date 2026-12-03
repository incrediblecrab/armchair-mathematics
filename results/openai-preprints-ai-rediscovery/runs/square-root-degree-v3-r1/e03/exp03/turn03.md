```python
from itertools import product, combinations
from math import comb, isqrt
from collections import Counter

# Extend the weighted exclusion to ALL odd arities: an analytic cutoff plus
# exact finite checks. Put s = binom(n+1,(n+1)/2)/2^(n+1). Each singleton
# magnitude is <= t=s(1+3/n) plus exceptions of total mass <= j*s, where
# j=[|A|=1]+[|B|=1]+[|A xor B|=n-1]. Indeed each of the three shifted
# coefficients has magnitude <= s/n except at levels 1 and n+2.
# There is a supported mask S missing <= 2 coordinates (two-layer argument).
# Charging inside S by Cauchy and each missing nonzero singleton to its own
# support gives weighted ratio <= ||A_S||_2 + ||A_out||_1
# <= t*(sqrt(n)+2) + j*s. The central-binomial recurrence gives
# s <= 1/sqrt(3*(n+1)/2+1). For n >= 576 even j=3 suffices:
# sqrt(2/3)*(1+5/24+3/24^2+6/24^3) < 1.
assert 2*(24**3 + 5*24**2 + 3*24 + 6)**2 < 3*24**6

def profiles(n, need):
    if n < 13:
        for i in range(n+1):
            for j in range(n-i+1):
                for k in range(n-i-j+1):
                    yield (i,j,k,n-i-j-k)
        return
    # If the full mask vanishes, at least one shifted term there must
    # have index in {1,3,n,n+2}: otherwise all three have magnitude at
    # most 3*s/[n*(n-2)], whose sum is < |c_n| = s/n.
    # If need>=1 the singleton exceptional-index test is stronger.
    options = ([(1,3,1),(2,3,1),(1,2,n-1)] if need else
               [(i,3,a) for i in (1,2) for a in (1,n-2,n)]
               + [(1,2,d) for d in (0,2,n-1)])
    seen = set()
    for i,j,v in options:
        u,w = (z for z in range(4) if z not in (i,j))
        N = [0]*4
        for x in range(v+1):
            N[i],N[j] = x,v-x
            for y in range(n-v+1):
                N[u],N[w] = y,n-v-y
                K = tuple(N)
                if K not in seen:
                    seen.add(K)
                    yield K

def check(n, stats, failures):
    den = 2**(n+1)
    c = [0]*(n+3)
    c[1] = comb(n+1,(n+1)//2)
    for k in range(1,n+1,2):
        c[k+2], rem = divmod(-k*c[k], n+1-k)
        assert not rem
    need = next((j for j in range(4) if
                 c[1]*((n+3)*(isqrt(n-1)+1+2)+j*n) > den*n),4)
    if n < 5:
        need = 0
    if need == 4 or (need == 3 and n >= 5):
        stats["analytic arities"] += 1
        return
    for N in profiles(n,need):
        a,b,d = N[1]+N[3],N[2]+N[3],N[1]+N[2]
        if (a==1)+(b==1)+(d==n-1) < need:
            continue
        def terms(k):
            w = sum(k)
            return (c[w],c[w+a-2*(k[1]+k[3])+1],
                    c[w+b-2*(k[2]+k[3])+1],c[w+d-2*(k[1]+k[2])+2])
        full = terms(N)
        signs = [(e,h) for e,h in product((-1,1),repeat=2)
                 if full[0]+e*full[1]+h*full[2]+e*h*full[3]==0]
        if not signs:
            continue
        singles = [terms(tuple(int(i==j) for j in range(4))) if N[i]
                   else (0,0,0,0) for i in range(4)]
        rows = None
        for e,h in signs:
            def alias(t): return t[0]+e*t[1]+h*t[2]+e*h*t[3]
            v = tuple(abs(alias(t)) for t in singles)
            # A second sufficient test uses the actual singleton numerators.
            omitted = sum(sorted([x for m,x in zip(N,v) for _ in range(min(m,2))],
                                 reverse=True)[:2])
            if omitted <= den and sum(m*x*x for m,x in zip(N,v)) <= (den-omitted)**2:
                stats["charging"] += 1
                continue
            if rows is None:
                rows = []
                for i in range(4):
                    for j in range(i,5): # j=4 means just one omission
                        k = tuple(m-(u==i)-(u==j) for u,m in enumerate(N))
                        if min(k)>=0:
                            rows.append((k,terms(k)))
            high = [k for k,t in rows if alias(t)]
            # For a mixture of orbit-uniform masks let W be the total
            # weight and K_i the weighted sum of class intersection sizes.
            # E <= 1 iff sum_i W*N_i^2*v_i^2/K_i <= den^2.
            vv = [m*m*x*x for m,x in zip(N,v)]
            def cert(K,W):
                p,q = 0,1
                for z,k in zip(vv,K):
                    if z:
                        if k == 0: return False
                        p,q = p*k+W*z*q,q*k
                return p<=den*den*q
            if any(cert(k,1) for k in high):
                stats["one"] += 1
            elif any(cert(tuple(x+y for x,y in zip(k,l)),2)
                     for k,l in combinations(high,2)):
                stats["pair"] += 1
            else:
                ok = False
                for cut in (n-1,n-2):
                    pool = [k for k in high if sum(k)>=cut]
                    if not pool: continue
                    K,W = [0]*4,0
                    for k in pool:
                        w = 1
                        for m,x in zip(N,k): w *= comb(m,m-x)
                        W += w
                        for i in range(4): K[i] += w*k[i]
                    if cert(K,W): ok = True; break
                if ok:
                    stats["mixture"] += 1
                else:
                    failures.append((n,N,e,h,v,high))

stats, failures = Counter(), []
for n in range(1,576,2):
    check(n,stats,failures)
print("finite branches (full-support and analytic profile skips not counted):",stats)
print("remaining",len(failures),"by arity",Counter(x[0] for x in failures))
print("first unresolved", failures[:8])
```

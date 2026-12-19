```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from collections import Counter

def powers(ray, p):
    m = p*p
    return (m,p,2*m,m,0) if ray == 1 else (m,p,0,m,2*p)

def targeted_triple(ray, p):
    i,k,j,s,r = powers(ray,p)
    Q,H = 2*p,p

    @lru_cache(None)
    def C(a,b):
        return comb(a,b) if 0 <= b <= a else 0

    out = []
    for e in (-1,0,1):
        X,T = p+e,p+e
        total = 0
        # n copies contribute dx from the k and r factors together.
        for n in range(min(k+r,H,X)+1):
            if r == 0:
                selections = C(s,T)*C(k,n)*C(j+s-T,H-n)
            else:
                assert j == 0
                # v of those dx choices came from r; H-n came from s.
                selections = C(s,H-n)*sum(
                    C(k,n-v)*C(r,v)*C(s+r-(H-n)-v,T)
                    for v in range(max(0,n-k),min(r,n)+1))
            if not selections:
                continue
            # b unmarked z choices come from the remaining k+r-n copies.
            splits = sum(C(k+r-n,b)*C(i,Q-H-b)*C(Q-n-b,X-n)
                         for b in range(min(k+r-n,Q-H,Q-X)+1))
            total += selections*splits
        out.append(total)
    C.cache_clear()
    return tuple(out)

def direct_triple(ray,p):
    # Independent multiplication in the actual seed variables (a,b,c,d).
    # Ptolemy gives the five numerators below, before any substitution.
    a,b,c = (1,0,0,0),(0,1,0,0),(0,0,1,0)
    da,dc,bc,c2 = (1,0,0,1),(0,0,1,1),(0,1,1,0),(0,0,2,0)
    atoms = [(a,b,c),(da,b,c),(b,da,dc),(b,bc,da,dc),(b,c,bc,c2,da)]
    exps = powers(ray,p)
    B = sum(exps)-2*p
    f = {(0,0,0,0):1}
    for terms,m in zip(atoms,exps):
        for _ in range(m):
            g = Counter()
            for (A0,B0,C0,H0),v in f.items():
                for A1,B1,C1,H1 in terms:
                    A2,B2,C2,H2 = A0+A1,B0+B1,C0+C1,H0+H1
                    if A2<=p+1 and B2<=B and C2<=2*p and H2<=p:
                        g[A2,B2,C2,H2] += v
            f = g
    return tuple(f.get((p+e,B,2*p,p),0) for e in (-1,0,1))

ps = [*range(1,65),80,96,128,160,192,256]
for ray in (1,2):
    strict = equal = zero_endpoint = 0
    best = prev = None
    increases = []
    benchmark_signs = Counter()
    for p in ps:
        L,M,R = targeted_triple(ray,p)
        if p <= 3:
            assert (L,M,R) == direct_triple(ray,p)
            print("ray,p,triple,minor:",ray,p,(L,M,R),M*M-L*R)
        delta = M*M-L*R
        if delta < 0:
            i,k,j,s,r = powers(ray,p)
            center = (p-i-k-r,k+r-2*p,2*p-k-j-s-r,p-s-r)
            print("FAIL: ray,p,powers,Laurent center,L,M,R,minor:",
                  ray,p,(i,k,j,s,r),center,L,M,R,delta)
            break
        if not L*R:
            zero_endpoint += 1
            continue
        strict += delta > 0
        equal += delta == 0
        rho = Fraction(M*M,L*R)
        bench = Fraction(p+1,p)**3
        benchmark_signs[(rho>bench)-(rho<bench)] += 1
        if best is None or rho < best[0]:
            best = (rho,p)
        if prev is not None and rho >= prev:
            increases.append(p)
        prev = rho
        if p in (4,8,16,32,64,128,256):
            # Each printed floor certifies an interval of width 10^-6.
            print("ray,p; floors of 10^6 * (rho, p*(rho-1), p^2*(rho-bench)):",
                  ray,p,*[v.numerator*10**6//v.denominator
                          for v in (rho,p*(rho-1),p*p*(rho-bench))])
    else:
        print("SUMMARY ray,strict,equal,zero endpoint,min-ratio p,nondecreases,"
              "signs vs benchmark:",ray,strict,equal,zero_endpoint,best[1],
              increases,dict(benchmark_signs))
```

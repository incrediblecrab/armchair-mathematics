```python
from functools import lru_cache
from itertools import accumulate
from math import prod
from collections import Counter

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def extensions(lam, m):
    for i, a in enumerate(lam):
        if i == 0 or a < lam[i-1]:
            yield lam[:i] + (a+1,) + lam[i+1:]
    if len(lam) < m:
        yield lam + (1,)

total = Counter()
examples = {}

def scan(v, s, r, targets):
    beta = (s+r,) + (s,)*(v-2) + (s-1,)
    n, m = sum(beta), 2*v
    x, T = r+2*v-1, s+2*v-1
    c, C = T//2, v*(v-1)//2
    limits = tuple(accumulate(beta))
    cells = [(i,j,a-j,sum(b >= j for b in beta[i+1:]))
             for i,a in enumerate(beta) for j in range(1,a+1)]
    # After substituting the two rectangle-plus-row formulas into Pieri:
    # N_beta = G * ([x-1] sum u(lambda+) - [2][x] u(lambda)),
    # u=q^(-C)U. The omitted cells supply all canceled denominators.
    gf = tuple(a+1+2*l for i,j,a,l in cells
               if j != s and not (i < 2 and j == s-1))
    D = sum(a+1+2*l for i,j,a,l in cells)
    dcore = D-sum(h-1 for h in gf)
    assert dcore == 2*n+v*v-v-v*s+x

    # Signed Kronecker substitution. This is a coefficient bound, not
    # interpolation: every individual u has 2v positive q-integer factors,
    # each of length at most 2*M+1, and its monomial shift costs no mass.
    M = s+r+2*v
    bound = prod(gf)*((x-1)*(m+1)+2*x)*(2*M+1)**m
    bits = 8*((bound.bit_length()+1+7)//8)
    B = 1 << bits
    one = [1]
    for _ in range(2*M+2):
        one.append((one[-1] << bits) + 1)
    def qi(h):
        assert h >= 1
        return one[h-1]
    def units(d):
        return ((1 << (bits*(d+1)))-1)//(B-1)
    coreunit, unit = units(dcore), units(D)
    cmask, mask = coreunit*(B//2), unit*(B//2)
    G = prod(qi(h) for h in gf)
    diag = prod(qi(a+2*l+2) for i,j,a,l in cells)

    @lru_cache(maxsize=8192)
    def u(lam):
        b = tuple((lam[i] if i<len(lam) else 0)+m-1-i for i in range(m))
        H = sum(a >= c for a in b)
        if H not in (v,v+1):
            return 0
        high = b[:H][::-1]
        low = tuple(T-1-a for a in b[H:])
        E = ((c,) if H == v else ()) + high
        I = (() if H == v else (c,)) + low + (M+1,)
        shift = sum(b)-C
        out = 1
        for i in range(v):
            L, R = max(E[i],I[i]), min(E[i+1],I[i+1])
            if R <= L:
                return 0
            shift -= R
            out *= qi(R-L)*qi(R+L-T+1)
        assert shift >= 0
        return out << (bits*shift)

    def valuation(z):
        return ((z & -z).bit_length()-1)//bits
    def digit(z, bias, d):
        return (((z+bias) >> (d*bits)) & (B-1)) - B//2

    cnt = Counter(sources=1)
    for lam, partial in targets:
        if len(lam)>m or any(a>b for a,b in zip(partial,limits)):
            continue
        cnt["pairs"] += 1
        left = qi(x-1)*sum(u(lp) for lp in extensions(lam,m))
        right = qi(2)*qi(x)*u(lam)
        core = left-right
        if lam == beta:
            assert G*core == diag, (beta,lam)
            cnt["diagonals"] += 1

        tie = right != 0 and (not core or valuation(core)>valuation(right))
        if tie:
            cnt["equal_leading"] += 1
        if not core:
            cnt["zero"] += 1
            if tie:
                cnt["tie_zero"] += 1
                examples.setdefault("tie_zero", (beta,lam,valuation(right)))
            continue

        cnt["nonzero"] += 1
        missing = cmask ^ ((core+cmask) & cmask)
        if missing:
            cnt["negative_core_polynomials"] += 1
            d = valuation(missing)
            examples.setdefault("negative_core",
                (beta,lam,d,digit(core,cmask,d),tuple(sorted(gf))))
        p = G*core
        signed = p+mask
        assert 0 <= signed < 1 << (bits*(D+1))
        missing = mask ^ (signed & mask)
        if missing:
            d = valuation(missing)
            print("CANDIDATE beta,lambda,k,d,coefficient:",
                  beta,lam,2,d,digit(p,mask,d),flush=True)
            raise SystemExit
        positive = ((p+mask-unit) & mask).bit_count()
        lo = valuation(p)
        hi = (p.bit_length()-1)//bits
        assert lo+hi == D
        cnt["positive_coefficients"] += positive
        cnt["interior_zeros"] += hi-lo+1-positive
        if tie:
            delay = lo-valuation(right)
            if delay > examples.get("max_nonzero_delay",(0,))[0]:
                examples["max_nonzero_delay"] = (
                    delay,beta,lam,valuation(right),lo,hi,digit(p,mask,lo),
                    tuple(sorted(gf)),
                    tuple(digit(core,cmask,j) for j in range(lo,dcore-lo+1)))
    u.cache_clear()
    assert cnt["diagonals"] == 1
    return cnt

for n in range(7,33):
    targets = [(p,tuple(accumulate(p))) for p in partitions(n,n)]
    row = Counter()
    for v in range(3,(n-1)//2+1):
        for s in range(2,(n-1)//v+1):
            r = n+1-v*s
            assert r >= 2
            row.update(scan(v,s,r,targets))
    total.update(row)
    print(n, dict(row), flush=True)
print("TOTAL",dict(total))
print("EXAMPLES",examples)
```

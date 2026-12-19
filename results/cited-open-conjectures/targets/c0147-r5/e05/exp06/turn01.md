```python
from collections import Counter
from functools import cache
from itertools import product, accumulate

def matchings(E):
    if not E:
        yield 1, ()
        return
    for j in range(1, len(E)):
        for sign, tail in matchings(E[1:j] + E[j+1:]):
            yield (-1)**(j-1) * sign, ((E[0], E[j]),) + tail

def experiment(mu, lam):
    r, n = len(mu), sum(mu)
    assert sum(lam) == n
    cells = [(w-j, sum(v >= j for v in mu[i+1:]))
             for i, w in enumerate(mu) for j in range(1, w+1)]
    D = sum(a + 2*l + 1 for a, l in cells)
    L = D + 4
    one = [1] + [0]*L

    # Multiply a series by a product of (1-q^e)^v modulo q^(L+1).
    def times(f, factors):
        g = f.copy()
        for e, v in factors.items():
            assert e > 0
            for _ in range(max(v, 0)):
                for i in range(L, e-1, -1):
                    g[i] -= g[i-e]
            for _ in range(max(-v, 0)):
                for i in range(e, L+1):
                    g[i] += g[i-e]
        return g

    def admissible(shape, wt):
        return min(wt) >= 0 and all(
            x >= y for x, y in zip(accumulate(shape), accumulate(sorted(wt, reverse=True))))

    @cache
    def weight(shape, wt):
        # [y^wt] P_shape(y;q,q^2), by horizontal-strip branching.
        assert sum(shape) == sum(wt)
        if not admissible(shape, wt):
            return [0]*(L+1)
        if shape == wt or len(shape) == 1:
            return one
        if shape[-1]:
            b = shape[-1]
            return weight(tuple(x-b for x in shape), tuple(x-b for x in wt))
        h = len(shape)-1
        ans = [0]*(L+1)
        for nu in product(*(range(shape[i+1], shape[i]+1) for i in range(h))):
            if sum(nu) != sum(wt[:-1]) or not admissible(nu, wt[:-1]):
                continue
            fac = Counter()
            for j in range(h):
                for i in range(j+1):
                    u = 1+2*(j-i)
                    fac[u+shape[i]-nu[j]] += 1
                    fac[u+nu[i]-shape[j+1]] += 1
                    fac[u+nu[i]-nu[j]] -= 1
                    fac[u+shape[i]-shape[j+1]] -= 1
            g = times(weight(nu, wt[:-1]), fac)
            ans = [x+y for x, y in zip(ans, g)]
        return ans

    E = tuple((lam[i] if i < len(lam) else 0)+2*r-1-i for i in range(2*r))
    S = [0]*(L+1)
    surviving = []
    for sign, pairs in matchings(E):
        wt = tuple(sorted((a+b-(2*r-1) for a,b in pairs), reverse=True))
        if not admissible(mu, wt):
            continue
        shift = sum(b for a,b in pairs)-r*(r-1)//2
        assert shift >= 0 and sum(wt) == n
        fac = Counter(a-b for a,b in pairs)
        fac[1] -= r
        g = times(weight(mu, wt), fac)
        for i in range(shift, L+1):
            S[i] += sign*g[i-shift]
        surviving.append((sign, shift, wt))

    # Divide by the finite CT norm, then multiply by normalized c'_mu.
    fac = Counter(a+1+2*l for a,l in cells)
    fac[1] -= n
    for j in range(r):
        for i in range(j):
            u = mu[i]-mu[j]+2*(j-i)
            fac[u-1] += 1
            fac[u+1] -= 1
    F = times(S, fac)
    assert not any(F[D+1:]) and F[:D+1] == F[D::-1], (mu, lam, "degree/reciprocity")
    F = F[:D+1]
    nz = [i for i,x in enumerate(F) if x]
    neg = [(i,F[i]) for i in nz if F[i]<0]
    print("mu", mu, "lambda", lam, "D", D, "matchings", len(surviving),
          "support", (nz[0],nz[-1]) if nz else None, "positive", sum(x>0 for x in F),
          "negative", neg[:2], "middle", F[D//2], flush=True)
    if n <= 36:
        print("  (sign,q-shift,weight)", surviving, flush=True)
    weight.cache_clear()

for mu, lam in [((7,6,3,2),(4,4,3,3,3,1)),
                ((7,6,5,2),(5,5,4,4,2)),
                ((8,6,4,3),(5,4,3,3,3,3))]:
    experiment(mu, lam)
for m in range(9, 21):
    experiment((2*m-2,m+6,m-4), (m+5,m+1,m-1,m-5))
```

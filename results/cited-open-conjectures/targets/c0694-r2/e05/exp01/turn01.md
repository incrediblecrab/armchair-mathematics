```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod

@lru_cache(None)
def parts(n, cap=16):
    if n == 0:
        return ((),)
    return tuple((a,) + b for a in range(min(n, cap), 0, -1)
                 for b in parts(n-a, a))

def z(lam):
    return prod(a**k * factorial(k) for a, k in Counter(lam).items())

@lru_cache(None)
def chi(lam, mu):
    if not mu:
        return int(not lam)
    # Rim-hook removal by moving a bead on a 16-runner-position beta set.
    beta = tuple((lam[i] if i < len(lam) else 0) + 15-i for i in range(16))
    total = 0
    for b in beta:
        a = b-mu[0]
        if a < 0 or a in beta:
            continue
        new = sorted((set(beta)-{b}) | {a}, reverse=True)
        nu = tuple(v for i, x in enumerate(new) if (v := x-15+i) > 0)
        total += (-1)**sum(a < x < b for x in beta) * chi(nu, mu[1:])
    return total

def typ(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = p[j], k+1
            lengths.append(k)
    return tuple(sorted(lengths, reverse=True))

I = tuple(range(16))
def mul(g,h):
    return tuple(h[i] for i in g)
def perm(*cycles, n=16):
    p = list(range(n))
    for cyc in cycles:
        for i,j in zip(cyc, cyc[1:]+cyc[:1]):
            p[i] = j
    return tuple(p)

T = [perm((i,j)) for i,j in combinations(I,2)]
forb = {mul(t,u) for i,t in enumerate(T) for u in T[:i]}
gamma = perm((0,1,2,3))
gam_types = Counter(tuple(a for a in typ(mul(t,gamma)) if a>1) for t in T)
print("120 candidate centers of gamma:", gam_types)
zero = [lam for lam in parts(16)
        if sum(a*(a-1)//2-i*a for i,a in enumerate(lam)) == 0]

for cycles in [((0,1,2,3,4),), ((0,1,2,3),(4,5))]:
    k = sum(map(len,cycles))
    c = perm(*cycles)
    K = {tuple(range(k))}
    for cyc in cycles:
        r = perm(cyc,n=k)
        old = K.copy()
        for _ in range(len(cyc)-1):
            old = {mul(s,r) for s in old}
            K |= old
    H_size = len(K)*factorial(16-k)
    htypes = Counter()
    for r in K:
        for lam in parts(16-k):
            htypes[tuple(sorted(typ(r)+lam, reverse=True))] += factorial(16-k)//z(lam)
    assert sum(htypes.values()) == H_size
    fixed = sum(mult*z(mu) for mu,mult in htypes.items())
    # An S16 centralizer has no odd elements precisely for distinct odd cycle lengths.
    excess = sum(mult*z(mu) for mu,mult in htypes.items()
                 if all(a%2 for a in mu) and len(mu)==len(set(mu)))
    even, odd = (fixed+excess)//(2*H_size), (fixed-excess)//(2*H_size)
    dimker, rem = divmod(sum(mult*sum(chi(lam,mu)**2 for lam in zero)
                             for mu,mult in htypes.items()), H_size)
    assert rem == 0 and (even+odd-dimker)%2 == 0
    rank = (even+odd-dimker)//2

    def orbitkey(p):
        seen = set()
        nxt, gap = [0]*k, [0]*k
        for i in range(k):
            j = p[i]
            while j>=k:
                seen.add(j)
                gap[i] += 1
                j = p[j]
            nxt[i] = j
        rest = []
        for i in range(k,16):
            if i not in seen:
                j, a = i, 0
                while j not in seen:
                    seen.add(j)
                    j, a = p[j], a+1
                rest.append(a)
        return (min(tuple(sorted((r[i],r[nxt[i]],gap[i]) for i in range(k)))
                    for r in K), tuple(sorted(rest)))

    bad0 = {orbitkey(p) for p in forb}
    badc = {orbitkey(mul(p,c)) for p in forb}
    pins = {orbitkey(I),orbitkey(c)}
    assert len(pins)==2 and not pins & (bad0|badc)
    print("branch", tuple(map(len,cycles)), "|H|", H_size,
          "odd rows", odd, "even columns", even, "exact rational rank", rank,
          "unrestricted count nullity", even-rank,
          "zero orbits at id,c,both,union", (len(bad0),len(badc),len(bad0&badc),len(bad0|badc)),
          "pinned ones", len(pins))
```


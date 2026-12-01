```python
from itertools import combinations_with_replacement, product
from math import comb, prod

def flag_profiles(r):
    profiles = []
    for mask in range(1 << (r - 1)):
        ranks = [d for d in range(1, r) if mask & (1 << (d - 1))]
        terms = {}
        for q in combinations_with_replacement(range(4), len(ranks)):
            s = [d - v for d, v in zip(ranks, q)]
            if s and (s[0] < 0 or any(a > b for a, b in zip(s, s[1:]))):
                continue
            key = (int(1 in q) + 2 * int(2 in q), s[-1] if s else 0)
            terms[key] = terms.get(key, 0) + prod(comb(b, a) for a, b in zip(s, s[1:]))
        profiles.append(terms)
    return profiles

def gamma(r, profiles, l, m, n):
    pairs = l*m + comb(m, 2)
    plane = (1, l + m, 1 + pairs, l + 2*pairs)
    beta = [sum(v * plane[h] * comb(n, s) for (h, s), v in terms.items())
            for terms in profiles]
    for j in range(r - 1):
        bit = 1 << j
        for mask in range(len(beta)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    assert min(beta) >= 0
    full = len(beta) - 1
    return tuple(sum(beta[full ^ S] for S in range(1 << (r - 2))
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

def expand_H(r, g):
    return tuple(sum(v * comb(r - 1 - 2*k, j - k) for k, v in enumerate(g)
                     if 0 <= j-k <= r-1-2*k) for j in range(r))

def explicit_H(r, l, m, n):
    # Independent Theorem 4.1 computation, discovering flats from the rank oracle.
    L = (1 << l) - 1
    B = ((1 << m) - 1) << l
    O = ((1 << n) - 1) << (l+m)
    E = L | B | O
    rk = [min(r, (F & O).bit_count() +
              min(3, (F & B).bit_count() + min(2, (F & L).bit_count())))
          for F in range(E+1)]
    bits = [1 << j for j in range(l+m+n)]
    flats = sorted((F for F in range(E+1)
                    if all(rk[F | b] > rk[F] for b in bits if not F & b)),
                   key=lambda F: (rk[F], F))
    H = {0: (1,)}
    for Y in flats[1:]:
        mu = {Y: 1}
        for F in reversed(flats):
            if F != Y and F & Y == F:
                mu[F] = -sum(v for Z, v in mu.items() if F & Z == F)
        h = [(-1)**rk[Y] * mu[0]] + [0] * (rk[Y] - 1)
        for F, v in mu.items():
            gap = rk[Y] - rk[F]
            if gap >= 2:
                for j, a in enumerate(H[F]):
                    for t in range(1, gap):
                        h[j+t] += (-1)**gap * v * a
        H[Y] = tuple(h)
    return H[E]

def Q(g):
    a, b, c = g
    return 4*b - 16*a - c

for r in (5, 6):
    profiles = flag_profiles(r)
    grid = list(product(range(2), range(3), range(r)))
    samples = {(u,v,w): gamma(r, profiles, 3+u, 2+v, r-3+w) for u,v,w in grid}
    C = {}
    for i,j,k in grid:
        stencil = [(p, (-1)**(i+j+k-u-v-w)*comb(i,u)*comb(j,v)*comb(k,w))
                   for p in grid for u,v,w in [p] if u <= i and v <= j and w <= k]
        C[i,j,k] = tuple(sum(s * samples[p][t] for p,s in stencil) for t in range(3))

    def reconstruct(u,v,w):
        return tuple(sum(comb(u,i)*comb(v,j)*comb(w,k)*C[i,j,k][t]
                         for i,j,k in grid) for t in range(3))

    for u,v,w in grid + [(2,3,r), (8,13,21), (256,64,32)]:
        assert reconstruct(u,v,w) == gamma(r, profiles, 3+u, 2+v, r-3+w)

    print("rank", r, "base gamma", samples[0,0,0],
          "min Newton coefficients of a,b,c", tuple(min(g[t] for g in C.values()) for t in range(3)))
    for i,j in product(range(2), range(3)):
        print("Q row", (i,j), [Q(C[i,j,k]) for k in range(r)])
    for l,m,n in [(3,2,r-3), (4,3,r-2)]:
        h = explicit_H(r,l,m,n)
        assert h == expand_H(r, gamma(r,profiles,l,m,n))
        print("Theorem 4.1 H ascending", (r,l,m,n), h)

    if min(map(Q,C.values())) >= 0 and Q(C[0,0,0]) > 0:
        print("Global certificate; sharp lower bound for Q:", Q(C[0,0,0]))
    else:
        offsets = [*range(33), 64, 256]
        failures = 0
        worst = None
        for w in offsets:
            A = {(i,j): tuple(sum(comb(w,k)*C[i,j,k][t] for k in range(r))
                              for t in range(3)) for i,j in product(range(2),range(3))}
            for u,v in product(offsets, repeat=2):
                g = tuple(sum(comb(u,i)*comb(v,j)*a[t] for (i,j),a in A.items())
                          for t in range(3))
                if Q(g) <= 0:
                    failures += 1
                    a,b,c = g
                    item = (b*b-4*a*c, (r,3+u,2+v,r-3+w), g, Q(g), expand_H(r,g))
                    if worst is None or item < worst:
                        worst = item
        print("Q<=0 count", failures, "least D among them; parameters,gamma,Q,H", worst)
```

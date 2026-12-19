```python
from functools import lru_cache
from itertools import combinations
from sympy import primerange, primitive_root

def search(p, m):
    h = (p - 1) // m
    g = int(primitive_root(p))
    C = [[pow(g, i + m*j, p) for j in range(h)] for i in range(m)]
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    powers = [pow(w, h, p) for w in range(p)]
    tags = {v: i for i, v in enumerate(sorted(set(powers[1:])))}
    flat = (1 << p) - 1

    def bit(u, w):
        return 1 << (u if not w else p + m*u + tags[powers[w]])

    def cost(mask):
        return (mask & flat).bit_count() + h*(mask >> p).bit_count()

    @lru_cache(None)
    def internal(i, b, c):
        s = C[i][0]
        mask = bit(b, c*s % p)  # chord to P(0)
        for t in C[i][1:]:
            mask |= bit(b, c*(s+t) % p)
        return mask

    @lru_cache(maxsize=180000)
    def cross(i, j, a, b, c, d):
        s = C[i][0]
        mask = 0
        for t in C[j]:
            v = inv[(t-s) % p]
            u = (b*t-a*s)*v % p
            w = (d*t*t-c*s*s)*v % p
            mask |= bit(u, w)
        return mask

    def extend(B, A, mask, b, c):
        j = len(B)
        mask |= internal(j, b, c)
        for i, (a, d) in enumerate(zip(B, A)):
            mask |= cross(i, j, a, b, d, c)
        return mask

    # Rotate cosets so c_0 != 0, scale z to c_0=1, and shear y to b_0=0.
    # Scale y so the first subsequent nonzero b is 1. Constant b is planar.
    B0, A0 = (0,)*(m-1) + (1,), (1,) + (0,)*(m-1)
    seed = 0
    for j in range(m):
        seed = extend(B0[:j], A0[:j], seed, B0[j], A0[j])
    best, witness = cost(seed), (B0, A0)

    def visit(B, A, mask):
        nonlocal best, witness
        j = len(B)
        if j == m:
            if any(B) and cost(mask) < best:
                best, witness = cost(mask), (B, A)
            return
        bs = range(p) if any(B) else ((1,) if j == m-1 else (0, 1))
        for b in bs:
            for c in range(p):
                new = extend(B, A, mask, b, c)
                if cost(new) < best:
                    visit(B+(b,), A+(c,), new)

    visit((0,), (1,), internal(0, 0, 1))
    B, A = witness
    P = [(0, 0, 0)] + [(t, b*t % p, c*t*t % p)
                         for S, b, c in zip(C, B, A) for t in S]
    dirs = {((y-Y)*inv[(x-X) % p] % p, (z-Z)*inv[(x-X) % p] % p)
            for (x,y,z), (X,Y,Z) in combinations(P, 2)}
    Z = {u for u,w in dirs if not w}
    K = {(u,powers[w]) for u,w in dirs if w}
    j = next(i for i in range(m) if B[i])
    x,y,z = P[1]
    X,Y,T = P[2]
    a,b,c = P[1+j*h]
    det = (x*(Y*c-T*b) - y*(X*c-T*a) + z*(X*b-Y*a)) % p
    assert len(set(P)) == p and det and len(dirs) == best == len(Z)+h*len(K)
    print(f"p={p} index={m} h={h} min={best} Z={len(Z)} K={len(K)} "
          f"g={g} b={B} c={A} det={det}", flush=True)
    if best <= p:
        print("COUNTEREXAMPLE", sorted(P), "Z", sorted(Z), "K", sorted(K), flush=True)
        return True
    cross.cache_clear()
    return False

for m, limit in [(2, 101), (3, 43), (4, 17), (5, 11)]:
    for p in primerange(5, limit+1):
        p = int(p)
        if (p-1) % m == 0 and (p-1)//m >= 2 and search(p, m):
            raise SystemExit
```

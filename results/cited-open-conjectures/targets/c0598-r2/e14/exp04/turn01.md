```python
from itertools import product
from collections import Counter, deque
from functools import lru_cache

def search(d, cap):
    def norm(v):
        u = next(x for x in v if x)
        return tuple(x * u % 3 for x in v)

    P = [v for v in product(range(3), repeat=d) if any(v) and norm(v) == v]
    idx = {v: i for i, v in enumerate(P)}
    n = len(P)
    allbits = (1 << n) - 1
    basis = sum(1 << i for i, v in enumerate(P) if sum(x != 0 for x in v) == 1)
    H = [sum(1 << j for j, y in enumerate(P)
             if sum(u*v for u,v in zip(x,y)) % 3 == 0) for x in P]

    @lru_cache(None)
    def dual(S):
        # A spanned hyperplane has exactly one projective annihilator.
        out = 0
        for i, h in enumerate(H):
            t = S & h
            if t.bit_count() < d-1:
                continue
            common = allbits
            while t and common != 1 << i:
                b = t & -t
                t ^= b
                common &= H[b.bit_length()-1]
            if common == 1 << i:
                out |= common
        return out

    def close(S):
        while True:
            T = dual(S)
            if T.bit_count() > cap:
                return None
            U = dual(T)
            assert S & ~U == 0  # full-rank S: extend each ray to a basis
            if U.bit_count() > cap:
                return None
            if U == S:
                return S, T
            S = U

    # Monomial transformations fixing the unordered coordinate basis.
    gens = []
    for k in range(d):
        perm = []
        for v in P:
            w = list(v)
            if k == d-1:
                w[0] = -w[0] % 3
            else:
                w[k], w[k+1] = w[k+1], w[k]
            perm.append(idx[norm(w)])
        tables = []
        for pos in range(0,n,8):
            tab = [0]
            for j in perm[pos:pos+8]:
                tab += [x | 1 << j for x in tab]
            tables.append(tab)
        gens.append(tables)

    def orbit(s):
        seen = {s}
        todo = [s]
        while todo:
            x = todo.pop()
            digits = x.to_bytes((n+7)//8, 'little')
            for g in gens:
                y = sum(t[a] for t,a in zip(g,digits))
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

    assert close(basis) == (basis,basis)
    seen_closed = {basis}
    seen_seeds = set()
    q = deque([basis])
    orbits, labeled = Counter({d:1}), Counter({d:1})
    over = attempts = 0
    while q:
        S = q.popleft()
        if S.bit_count() >= cap:
            continue
        for i in range(n):
            R = S | 1 << i
            if R == S or R in seen_seeds or R in seen_closed:
                continue
            seen_seeds.update(orbit(R))
            attempts += 1
            pair = close(R)
            if pair is None:
                over += 1
                continue
            A,X = pair
            if A in seen_closed:
                continue
            images = orbit(A)
            seen_closed.update(images)
            sz = A.bit_count()
            orbits[sz] += 1
            labeled[sz] += len(images)
            q.append(A)
    print("dimension, cap, seed-orbits tested, over-cap:",d,cap,attempts,over)
    print("normal-set size : (monomial orbits, labeled closed sets containing fixed basis)")
    print({k:(orbits[k],labeled[k]) for k in sorted(orbits)}, flush=True)

# Necessity of this search: write A for selected normals, X for retained rays.
# No winning opening implies dual(A) <= X. For the reverse inclusion
# dual(X) <= A, normalize any normal basis a_i. Its dual rays w_i lie in X.
# By reciprocity the normals assigned to w_i evaluate diagonally and
# nonsingularly on the original cop vertices v_i. For any vertex z,
# a_z(w_i) and a_{w_i}(z) have identical zero status, also when z=w_i.
# Thus exchanging basis position i for z preserves independence on the
# normal side iff it does on the vertex side. By basis exchange, EVERY
# vertex basis corresponds to a normal basis. Applying the diagonal
# argument to that basis gives its vertex-dual rays among A. Hence both
# dual operations above are mandatory, not a polarity assumption.
# Moreover S <= dual(dual(S)) for every spanning S, so in any passing
# assignment A = dual(dual(A)). Lower rank gives a dominating normal basis
# of size <= d-1: a common zero would be isolated by reciprocity.
search(4,40)
search(5,32)
```

```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

slots = [
    {0, 1+i, 5+(i-1) % 4, 5+i}
    for i in range(4)
]
hall = []
for mask in range(16):
    neighbors = set().union(*(slots[i] for i in range(4) if mask >> i & 1))
    hall.append((len(neighbors), tuple(i for i in range(4) if not (mask >> i & 1))))

@cache
def rank(c):
    return min(n + sum(c[i] for i in outside) for n, outside in hall)

# Four copies saturate the four slots of a class. Type 4 means full;
# every other type coordinate is the actual size of a partial subset.
def flat(c):
    for i in range(4):
        if c[i] < 4:
            ext = c[:i] + (c[i]+1,) + c[i+1:]
            if rank(ext) == rank(c):
                return False
    return True

types = sorted(filter(flat, product(range(5), repeat=4)), key=lambda c: (rank(c), c))
r = list(map(rank, types))
pred = [[s for s in range(t) if all(a <= b for a, b in zip(types[s], T))]
        for t, T in enumerate(types)]
assert (len(types), sum(map(len, pred)), r[-1]) == (264, 6766, 9)

@cache
def gamma(sizes):
    counts = [tuple(n if a == 4 else a for a, n in zip(T, sizes)) for T in types]
    mob = [[(0, 1)]]
    H = [[1]]
    for t in range(1, len(types)):
        # m[s][j] aggregates mu(U,V) over U of type s and U <= V < T
        # of relative rank j, for one fixed flat T of type t.
        m = {s: [0]*(r[t]-r[s]) for s in pred[t]}
        for v in pred[t]:
            nvt = prod(comb(b, a) for a, b in zip(counts[v], counts[t]))
            for s, mu_sv in mob[v]:
                m[s][r[v]-r[s]] += nvt * mu_sv

        col = [(t, 1)]
        h = [0]*r[t]
        for s, moments in m.items():
            d = r[t]-r[s]
            sign = 1 if d % 2 else -1
            prefix = 0
            for ell, moment in enumerate(moments):
                prefix += moment
                # Coefficient of x^ell in the reduced signed reverse kernel.
                k = sign * prefix
                for j, b in enumerate(H[s]):
                    h[ell+j] += b*k
            col.append((s, -prefix))
        assert h == h[::-1] and h[0] == (-1)**r[t] * dict(col)[0]
        mob.append(col)
        H.append(h)

    rem = H[-1].copy()
    g = []
    for j in range(5):
        g.append(rem[j])
        for k in range(9-2*j):
            rem[j+k] -= g[j]*comb(8-2*j, k)
    assert not any(rem)
    return tuple(g)

def canonical(a):
    return min(b[k:]+b[:k] for b in (a, a[::-1]) for k in range(4))

I = list(product(range(4), repeat=4))
grid = {a: gamma(canonical(tuple(4+i for i in a))) for a in I}
print("grid tuples / dihedral orbits:", len(grid), gamma.cache_info().currsize)

Q = {}
for a in I:
    q = [0]*5
    for b in product(*(range(i+1) for i in a)):
        w = (-1)**(sum(a)-sum(b)) * prod(comb(i, j) for i, j in zip(a, b))
        for j, c in enumerate(grid[b]):
            q[j] += w*c
    Q[a] = tuple(q)

def reconstruct(sizes):
    g = [0]*5
    for a, q in Q.items():
        w = prod(comb(n-4, i) for n, i in zip(sizes, a))
        for j in range(5):
            g[j] += w*q[j]
    return tuple(g)

assert all(reconstruct(tuple(i+4 for i in a)) == grid[a] for a in I)
assert all(Q[a] == Q[canonical(a)] for a in I)
outside = (8, 11, 15, 19)
assert reconstruct(outside) == gamma(outside)
print("independent off-grid gamma", outside, gamma(outside))

def margins(q):
    def scaled(d):
        return sum((-1)**j * d**(4-j) * c for j, c in enumerate(q))
    return q[0], -scaled(16), scaled(3), -scaled(1), q[4]

nz = [a for a in I if any(Q[a])]
print("nonzero / zero Q:", len(nz), len(I)-len(nz))
print("nonzero by total binomial degree:", sorted(Counter(map(sum, nz)).items()))
print("Q0000 and margins:", Q[(0,)*4], margins(Q[(0,)*4]))
for j, label in enumerate(("Q(0)", "-16^4 Q(-1/16)", "3^4 Q(-1/3)", "-Q(-1)", "[z^4]Q")):
    vals = [(margins(Q[a])[j], a) for a in nz]
    print(label, "minimum and index:", min(vals),
          "negative / zero among nonzero Q:", sum(v < 0 for v,a in vals), sum(v == 0 for v,a in vals))

print("All Q up to rotations and reflections (ascending powers of z):")
for a in I:
    if a == canonical(a):
        print("".join(map(str, a)), Q[a])
```

```python
from collections import Counter, defaultdict
from math import comb
from pathlib import Path
import pickle
import time
import sympy as sp

start = time.monotonic()

class OrbitReader(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("Expected only lists, dictionaries, and integers")

with Path("/tmp/pg42-chow-7f2e16fs/orbits.pkl").open("rb") as f:
    levels, sizes, down = OrbitReader(f).load()

def columns(s):
    while s:
        b = s & -s
        yield b.bit_length()
        s ^= b

def rank(s):
    basis = [0] * 5
    for v in columns(s):
        while v:
            j = v.bit_length() - 1
            if not basis[j]:
                basis[j] = v
                break
            v ^= basis[j]
    return sum(bool(v) for v in basis)

ranks = [[rank(s) for s in layer] for layer in levels]
assert all(sum(sz) == comb(31, k) for k, sz in enumerate(sizes))
cyclic = [[not any(ranks[k-1][j] < ranks[k][i] for j in down[k][i])
           for i in range(len(layer))] for k, layer in enumerate(levels)]

def gamma(h):
    d = len(h) - 1
    assert h == h[::-1]
    rem = list(h)
    g = []
    for i in range(d // 2 + 1):
        a = rem[i]
        g.append(a)
        for j in range(d - 2*i + 1):
            rem[i+j] -= a * comb(d-2*i, j)
    assert not any(rem)
    while len(g) > 1 and not g[-1]:
        g.pop()
    return tuple(g)

t = sp.Symbol("t")

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_negative(f):
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        a, b = seq[-2:]
        # A positive leading coefficient makes prem a positive multiple
        # of the ordinary remainder; primitive() removes positive content.
        bpos = b if b.LC() > 0 else -b
        c = -a.prem(bpos)
        assert not c.is_zero, "Expected a square-free factor"
        seq.append(c.primitive()[1])
    vm = variations([int(sp.sign(q.LC())) * (-1)**q.degree() for q in seq])
    vz = variations([int(sp.sign(q.TC())) for q in seq])
    return vm, vz

certs = {}
def certify(g):
    if g not in certs:
        p = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.ZZ)
        assert p.TC() > 0
        data = []
        for f, m in p.sqf_list()[1]:
            vm, vz = sturm_negative(f)
            data.append((int(f.degree()), int(m), vm, vz))
        certs[g] = tuple(data)
    return certs[g]

H = [[None for _ in layer] for layer in levels]
core = [[None for _ in layer] for layer in levels]
H[0][0] = (1,)
core[0][0] = (0, 0)
failures = []
cyclic_by_rank = Counter()
all_by_rank = Counter()
gamma_repeats = Counter()
minus_one = Counter()
labeled_cyclic = 0
checks = 0

for k, layer in enumerate(levels):
    for i, s in enumerate(layer):
        r = k - ranks[k][i]
        all_by_rank[r] += 1
        if not cyclic[k][i]:
            # Primal coloops are dual loops and do not alter the flat lattice.
            cores = {core[k-1][u] for u in down[k][i] if ranks[k-1][u] < ranks[k][i]}
            assert len(cores) == 1
            a, b = core[k][i] = cores.pop()
            assert a - ranks[a][b] == r
            H[k][i] = H[a][b]
            continue

        core[k][i] = (k, i)
        cyclic_by_rank[r] += 1
        labeled_cyclic += sizes[k][i]
        if k:
            # At depth j, cnt[u] counts actual subsets of orbit u, not
            # ordered deletion paths. Filter only after computing all counts.
            cnt = {i: 1}
            sums = defaultdict(lambda: [0] * (r+1))
            for j in range(1, k+1):
                n = k-j
                paths = defaultdict(int)
                for u, count in cnt.items():
                    for v, multiplicity in down[n+1][u].items():
                        paths[v] += count * multiplicity
                assert all(x % j == 0 for x in paths.values())
                cnt = {v: x//j for v, x in paths.items()}
                assert sum(cnt.values()) == comb(k, j)
                checks += 1
                for v, count in cnt.items():
                    if cyclic[n][v]:
                        d = r - (n - ranks[n][v])
                        assert 1 <= d <= r
                        row = sums[d]
                        for ell, a in enumerate(H[n][v]):
                            row[ell] += count * a

            # D H* = U in reverse inclusion: H_S = U_r - sum D_d H_T.
            h = [0] * (r+1)
            h[r] = (-1)**r
            for d, row in sums.items():
                sign = -(-1)**d
                for ell, a in enumerate(row):
                    if a:
                        assert ell+d <= r
                        for z in range(ell, ell+d+1):
                            h[z] += sign*a
            assert h.pop() == 0 and h[0] == h[-1] > 0
            H[k][i] = tuple(h)

        h = H[k][i]
        g = gamma(h)
        data = certify(g)
        counted = sum(m*(vm-vz) for deg, m, vm, vz in data)
        if counted != len(g)-1 or min(g) < 0:
            failures.append((list(columns(s)), r, h, g, data))
        gamma_repeats[sum(deg*(m-1) for deg, m, vm, vz in data)] += 1
        minus_one[len(h)-1 - 2*(len(g)-1)] += 1

assert all(h is not None for layer in H for h in layer)
full_h = H[31][0]
full_g = gamma(full_h)
print("Cyclic orbit counts by size:", [sum(layer) for layer in cyclic])
print("Cyclic orbits:", sum(cyclic_by_rank.values()), "labeled mass:", labeled_cyclic)
print("Cyclic orbit counts by dual rank:", sorted(cyclic_by_rank.items()))
print("All orbit counts by dual rank, including duals with loops:", sorted(all_by_rank.items()))
print("Certified deletion-depth totals:", checks)
print("Distinct gamma polynomials:", len(certs))
print("Excess gamma-root multiplicity -> number of cyclic orbits:", sorted(gamma_repeats.items()))
print("Multiplicity at x=-1 -> number of cyclic orbits:", sorted(minus_one.items()))
print("Failures:", len(failures), failures[:5])
print("Full PG dual: rank", 31-ranks[31][0], "gamma low to high:", full_g)
print("Full PG dual: (square-free degree, multiplicity, V(-infinity), V(0)):",
      certify(full_g))
print("Elapsed seconds:", round(time.monotonic()-start, 2))
```

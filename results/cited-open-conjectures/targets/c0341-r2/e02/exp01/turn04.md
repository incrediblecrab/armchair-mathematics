```python
from itertools import permutations
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Cover every simple planar core on at most six vertices by testing the
# maximal six-vertex cores. Added edges may be assigned arbitrarily long paths.
octa = nx.complete_multipartite_graph(2, 2, 2)
stack = nx.Graph([(0, 1), (2, 3), (3, 4), (4, 5)])
stack.add_edges_from((i, j) for i in (0, 1) for j in range(2, 6))
maximal = [g for g in nx.graph_atlas_g()
           if len(g) == 6 and g.number_of_edges() == 12 and nx.check_planarity(g)[0]]
assert len(maximal) == 2
assert all(sum(nx.is_isomorphic(g, h) for h in maximal) == 1 for g in (octa, stack))
assert not nx.is_isomorphic(octa, stack)

def rays(m, odd, base):
    # base=None computes just the recession cone, in (d,h).
    D = m + 1 + (base is not None)
    allbits = (1 << D) - 1
    R = [(tuple(int(i == j) for i in range(D)), allbits ^ (1 << j)) for j in range(D)]
    for j, I in enumerate(odd, D):
        c = 0 if base is None else sum(base[i] for i in I) - 7
        val = [sum(v[i] for i in I) - 2*v[m] + c*v[-1] for v, _ in R]
        neg = [i for i, t in enumerate(val) if t < 0]
        if not neg:
            continue  # Redundant row: previous active rows still describe every face.
        pos = [i for i, t in enumerate(val) if t > 0]
        bitj = 1 << j
        nxt = [(v, a | (bitj if val[i] == 0 else 0))
               for i, (v, a) in enumerate(R) if val[i] >= 0]
        on = [0]*j
        for i, (_, a) in enumerate(R):
            ib = 1 << i
            while a:
                b = a & -a
                on[b.bit_length()-1] |= ib
                a ^= b
        full = (1 << len(R)) - 1
        for i in pos:
            u, au = R[i]
            for t in neg:
                v, av = R[t]
                a = common = au & av
                if a.bit_count() < D-2:
                    continue
                other = full ^ (1 << i) ^ (1 << t)
                while a and other:
                    b = a & -a
                    other &= on[b.bit_length()-1]
                    a ^= b
                if not other:
                    w = tuple(val[i]*y - val[t]*x for x, y in zip(u, v))
                    g = reduce(gcd, w)
                    nxt.append((tuple(x//g for x in w), common | bitj))
        R = nxt
    return [v for v, a in R]

def lift(A, B, K, T, L):
    rhs = [T] + [K]*(len(A)-1)
    res = linprog(np.zeros(A.shape[1]), A_eq=A, b_eq=rhs, A_ub=B, b_ub=L,
                  bounds=(0, None), method="highs-ds")
    if res.status == 2:
        return None  # Only a flag. Never infer a counterexample from this.
    assert res.success, res.message
    ids = np.flatnonzero(res.x > 1e-9)
    f = [Fraction(float(res.x[i])).limit_denominator(10**6) for i in ids]
    den = lcm(*(x.denominator for x in f))
    w = np.array([int(x*den) for x in f], dtype=object)
    assert all(w >= 0) and list(A[:, ids] @ w) == [den*x for x in rhs]
    assert all(x <= den*y for x, y in zip(B[:, ids] @ w, L))
    return den

start = monotonic()
for name, G in (("octahedron", octa), ("K2_join_P4", stack)):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(E)
    aut = []
    for q in permutations(range(6)):
        image = [tuple(sorted((q[u], q[v]))) for u, v in E]
        if all(e in E for e in image):
            aut.append(tuple(E.index(e) for e in image))
    reps, seen = [], set()
    for p in range(1 << m):
        if p not in seen:
            orbit = {sum(((p >> i) & 1) << a[i] for i in range(m)) for a in aut}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            reps.append((p, len(orbit)))
    assert len(seen) == 1 << m
    C = []
    for mask in range(1, 1 << m):
        I = tuple(i for i in range(m) if (mask >> i) & 1)
        if not 3 <= len(I) <= 6:
            continue
        H = nx.Graph([E[i] for i in I])
        if all(d == 2 for _, d in H.degree()) and nx.is_connected(H):
            C.append((mask, I))
    C.sort(key=lambda c: (len(c[1]), c[1]))
    V = (np.arange(64)[None, :] >> np.arange(6)[:, None]) & 1
    A = np.vstack([np.ones(64, dtype=int), V])
    X = np.array([V[u] ^ V[v] for u, v in E])
    rec_cache = {}
    easy = hard = finite = shortcut = lp = patterns = 0
    flags, dens = [], set()
    print(name, "edges", E, "cycles", len(C), "total orbits", len(reps), flush=True)
    for idx, (p, mult) in enumerate(reps):
        if monotonic()-start > 278:
            print("STOP before orbit index", idx, "mask", p, flush=True)
            break
        parity = [(p >> i) & 1 for i in range(m)]
        base = [2-b for b in parity]
        B = X ^ np.array(parity)[:, None]
        odd = tuple(I for mask, I in C if (mask & p).bit_count() % 2)
        if odd not in rec_cache:
            rec_cache[odd] = rays(m, odd, None)
        for v in rec_cache[odd]:
            assert np.any(np.all(2*v[m]*B <= np.array(v[:m])[:, None], axis=0))
        if all(sum(parity[i] for i in I) <= 3 for I in odd):
            # For every finite point U=L-z*p has U(C)>=2K and U>=0.
            easy += 1
        else:
            hard += 1
            for v in rays(m, odd, base):
                *d, h, z = v
                if z == 0:
                    continue
                finite += 1
                K = h+2*z
                L = [x+z*b for x, b in zip(d, base)]
                U = [x-z*b for x, b in zip(L, parity)]
                if all(sum(U[i] for i in I) >= 2*K for I in odd):
                    assert min(U) >= 0
                    shortcut += 1
                else:
                    lp += 1
                    den = lift(A, B, K, 2*K+z, L)
                    if den is None:
                        flags.append((p, L, K, z))
                        if len(flags) <= 3:
                            print("RELAXATION FLAG", flags[-1], flush=True)
                    else:
                        dens.add(den)
        patterns += mult
    assert finite == shortcut+lp
    print(name, "orbits completed", easy+hard, "patterns covered", patterns,
          "easy/hard orbits", (easy, hard), "finite rays in hard orbits", finite,
          "empty lifts", shortcut, "LP lifts attempted", lp, "denominators", sorted(dens),
          "flags", len(flags), "elapsed seconds", round(monotonic()-start, 1), flush=True)
```

```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# A state is (black-vertex mask, mask of endpoints of monochromatic cycle edges).
# Bit i always denotes the original index i, including on the inner pentagon.
def states(step):
    out = []
    for m in range(32):
        touched = 0
        for i in range(5):
            j = (i + step) % 5
            if ((m >> i) ^ (m >> j)) & 1 == 0:
                e = (1 << i) | (1 << j)
                if touched & e:
                    break
                touched |= e
        else:
            assert touched.bit_count() == 2 and m.bit_count() in (2, 3)
            out.append((m, touched))
    assert len(out) == 10
    return out

U, V = states(1), states(2)
bad = [
    [(j, k) for j, (m, d) in enumerate(U) for k, (n, e) in enumerate(V)
     if not ((m ^ n) & (1 << i)) and ((d | e) & (1 << i))]
    for i in range(5)
]

def var(r, j):
    return 10*r + j + 1

def search(p, a, half_excess):
    # Rings 0..p-1 are outer; rings p..2p-1 are inner. All choose independently.
    majority = list(range(20*p + 1, 22*p + 1))
    cnf = CardEnc.equals(lits=majority, bound=p + half_excess,
                         top_id=22*p, encoding=EncType.seqcounter).clauses
    for r in range(2*p):
        opts = [var(r, j) for j in range(10)]
        cnf.append(opts)
        cnf.extend([-x, -y] for x, y in combinations(opts, 2))
        for j, (m, _) in enumerate(U if r < p else V):
            cnf.append([-opts[j], majority[r] if m.bit_count() == 3 else -majority[r]])
    for t in range(p):
        for i in range(5):
            s = p + (t + a[i]) % p
            cnf.extend([-var(t, j), -var(s, k)] for j, k in bad[i])
    with Solver(name='g4', bootstrap_with=cnf) as solver:
        if not solver.solve():
            return None
        pos = set(x for x in solver.get_model() if x > 0)
    return [(U if r < p else V)[next(j for j in range(10) if var(r, j) in pos)][0]
            for r in range(2*p)]

# Independent certificate check on the original graph, without the state tables or CNF.
def check(p, a, masks):
    adj = [set() for _ in range(10*p)]
    def edge(x, y):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    for t in range(p):
        for i in range(5):
            u, v = 5*t, 5*(p+t)
            edge(u+i, u+(i+1)%5)
            edge(v+i, v+(i+2)%5)
            edge(u+i, 5*(p+(t+a[i])%p)+i)
    assert all(len(ns) == 3 for ns in adj)
    black = [(m >> i) & 1 for m in masks for i in range(5)]
    seen, sizes = set(), Counter()
    for x in range(10*p):
        if x in seen:
            continue
        todo = [x]
        seen.add(x)
        n = 0
        while todo:
            y = todo.pop()
            n += 1
            for z in adj[y]:
                if z not in seen and black[z] == black[y]:
                    seen.add(z)
                    todo.append(z)
        sizes[n] += 1
    return 2*sum(black)-10*p, dict(sorted(sizes.items()))

base = Counter()
for m, _ in U:
    for n, _ in V:
        D, sizes = check(1, (0,)*5, [m,n])
        if max(sizes) <= 2:
            base[D] += 1
print("Petersen control: all legal labeled colorings by D:", sorted(base.items()), flush=True)

for p in (5, 7):
    results, strata, misses = Counter(), Counter(), []
    for tail in product(range(p), repeat=4):
        if next((x for x in tail if x), 0) != 1:
            continue
        a = (0,) + tail
        for h in (0, 1):  # D=0 first; reversal covers D=-2 if testing D=2.
            masks = search(p, a, h)
            if masks is not None:
                D, sizes = check(p, a, masks)
                assert D == 2*h and max(sizes) <= 2
                results[D] += 1
                strata[len(set(a)), D] += 1
                if a == (0,1,2,3,4):
                    print("witness p,a,U_masks,V_masks,D,component_size_histogram:",
                          p, a, masks[:p], masks[p:], D, sizes, flush=True)
                break
        else:
            misses.append(a)
    assert sum(results.values()) + len(misses) == (p**4-1)//(p-1)
    print("p =", p, "checked witnesses by minimum |D|:", sorted(results.items()),
          "by (#distinct shifts, minimum |D|):", sorted(strata.items()),
          "uncolored candidates:", misses, flush=True)
```

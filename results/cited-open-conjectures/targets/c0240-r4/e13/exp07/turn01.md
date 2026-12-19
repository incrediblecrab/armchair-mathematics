```python
from collections import defaultdict
from itertools import product
from math import comb, gcd, prod
import networkx as nx

def experiment(m, R, s, p, q, fine):
    R = set(R)
    assert q % 2 and gcd(m, q) == 1
    h = q // 2
    rows = [set((r+t) % m for r in R) for t in range(m)]
    punct = [(p+t) % m for t in range(m)]
    shared = sorted(rows[0] & rows[s])
    shared_t = [(c-p) % m for c in shared]
    bins = [(0, 0), (1, h), (h+1, q-1), (q, q)]
    bw = [sum(comb(q, k) for k in range(lo, hi+1)) for lo, hi in bins]
    target = 1 << (len(R)*q-1)

    def side(a, b):
        rr = sorted(rows[a])
        ans = defaultdict(int)
        common = 0
        for z in product(*[range(2) if c == punct[a] else range(4) for c in rr]):
            idx = dict(zip(rr, z))
            support = {c for c in rr if idx[c]}
            w = prod(bw[i] for i in z)
            if support <= rows[b] and idx.get(punct[b], 0) <= 1:
                common += w
                continue
            usable = sum(1 << t for t in range(m)
                         if support <= rows[t] and idx.get(punct[t], 0) != 3)
            choices = []
            for c, t in zip(shared, shared_t):
                i = idx[c]
                lo, hi = bins[i]
                if not (usable >> t & 1):
                    choices.append([(0, 1)])
                elif not fine or lo == hi:
                    choices.append([(hi, 1)])
                else:
                    w //= bw[i]
                    choices.append([(k, comb(q, k)) for k in range(lo, hi+1)])
            for selection in product(*choices):
                key = usable, tuple(k for k, _ in selection)
                ans[key] += w * prod(v for _, v in selection)
        assert sum(ans.values()) + common == target
        return ans, common

    L, common = side(0, s)
    Rw, common2 = side(s, 0)
    assert common == common2
    exclusive = target-common
    right = list(Rw)
    allright = (1 << len(right))-1
    # passmask[t][k]: right classes admitting t against left upper count k.
    coord = {t: j for j, t in enumerate(shared_t)}
    passmask = []
    for t in range(m):
        j = coord.get(t)
        passmask.append([
            sum(1 << i for i, (mask, v) in enumerate(right)
                if mask >> t & 1 and (j is None or k+v[j] < q))
            for k in range(q+1)
        ])

    twins = defaultdict(int)
    left_keys = {}
    rescued = 0
    for key, w in L.items():
        mask, v = key
        good = base = 0
        for t in range(m):
            if mask >> t & 1:
                bits = passmask[t][v[coord[t]] if t in coord else 0]
                good |= bits
                if t in (0, s):
                    base |= bits
        rescued += (good & ~base).bit_count()
        bad = allright ^ good
        twins[bad] += w
        left_keys[key] = bad

    G = nx.DiGraph()
    source, sink = -1, -2
    for j, key in enumerate(right):
        G.add_edge(j, sink, capacity=Rw[key])
    INF = exclusive+1
    left_id = {}
    for i, (bad, w) in enumerate(twins.items(), len(right)):
        left_id[bad] = i
        G.add_edge(source, i, capacity=w)
        b = bad
        while b:
            bit = b & -b
            G.add_edge(i, bit.bit_length()-1, capacity=INF)
            b -= bit
    cut, (A, B) = nx.minimum_cut(G, source, sink,
                                  flow_func=nx.algorithms.flow.preflow_push)
    keptL = [key for key, bad in left_keys.items() if left_id[bad] in A]
    keptR = [key for j, key in enumerate(right) if j in B]
    keptRmask = sum(1 << j for j in range(len(right)) if j in B)
    assert all(not (left_keys[key] & keptRmask) for key in keptL)
    optimum = common + sum(L[key] for key in keptL) + sum(Rw[key] for key in keptR)
    assert optimum == common + 2*exclusive-cut
    print(dict(m=m, s=s, p=p, q=q, resolution="exact-shared" if fine else "four-bin",
               signatures=(len(L), len(right)), third_shift_only_signature_pairs=rescued,
               common=common, exclusive=exclusive, mincut=cut, optimum=optimum,
               principal=target, gain=optimum-target), flush=True)
    if optimum > target:
        print("WIN: keep all common profiles and the following exclusive signatures;",
              "signature = (usable-shift mask, upper counts at usable shared punctures, zero elsewhere)")
        print("shared row order:", shared, "left:", keptL, "right:", keptR, flush=True)

for m, R, s, p, q in [
    (13, [0,1,3,4,6,7], 3, 7, 3),
    (11, [0,1,3,4,6], 1, 6, 5),
    (13, [0,1,3,4,6,8,10], 1, 0, 5),
]:
    for fine in (False, True):
        experiment(m, R, s, p, q, fine)
```

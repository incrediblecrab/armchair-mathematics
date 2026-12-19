```python
from pathlib import Path
import sys, time, pickle
from collections import Counter

work = Path("/tmp/five_caps_b6ihdrwr")
sys.path.insert(0, str(work))
import capsearch as cs

t0 = time.monotonic()
caps = list(cs.make_caps(11))
counts = Counter(c[0] for c in caps)
print("cap census:", sorted(counts.items()), flush=True)
assert counts == {5: 1, 7: 6, 9: 52, 11: 536}

sigs = []
for n in (5, 7, 9, 11):
    group = [c for c in caps if c[0] == n]
    assert group == caps[len(sigs):len(sigs)+len(group)]
    for cap in group:
        h, edges, terminals = cap
        A = cs.adj(h, edges)
        assert sorted(terminals) == [v for v in range(h) if len(A[v]) == 2]
        assert all(len(row) in (2, 3) and len(set(row)) == len(row) and v not in row
                   for v, row in enumerate(A))
    sigs.extend(cs.signature(c) for c in group)
    sizes = sorted(int(s.sum()) for s in sigs[-len(group):])
    print("order", n, "empty/min/median/max", sizes.count(0), sizes[0],
          sizes[len(sizes)//2], sizes[-1], "elapsed", round(time.monotonic()-t0, 2),
          flush=True)

    if n == 5:
        for state, ok in zip(cs.D, sigs[0]):
            a, b = zip(*(cs.pairs[d] for d in state))
            direct = all(a[i] != a[(i+1)%5] and
                         len({a[i-1], a[(i+1)%5], b[i]}) == 2 for i in range(5))
            assert direct == bool(ok)
    if n in (9, 11):
        with (work / f"through{n}.pkl").open("wb") as f:
            pickle.dump((caps[:len(sigs)], sigs), f, protocol=5)
    if n == 9:
        cs.search(caps[:len(sigs)], sigs)
        print("through-9 search elapsed", round(time.monotonic()-t0, 2), flush=True)
```

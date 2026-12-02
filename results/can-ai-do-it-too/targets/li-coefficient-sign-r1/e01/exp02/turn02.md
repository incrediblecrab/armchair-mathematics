```python
from functools import cache
from itertools import product

@cache
def parts(n, lo):
    if n == 0:
        return ((),)
    return tuple((j,) + q for j in range(lo, n + 1) for q in parts(n - j, j))

def leg_options(length):
    return [q for s in range(length + 1) for q in parts(s, 2)]

for c in (15, 16, 21):
    lengths = (1, 2, 12, c)
    n = 1 + sum(lengths)
    # Independent of the largest-at-center test: enumerate actual tip blocks.
    cert = {}
    choices = 0
    for A, B, C in product(*(leg_options(k) for k in lengths[1:])):
        tip = A + B + C
        hub = n - sum(tip)
        key = tuple(sorted(tip + (hub,)))
        cert.setdefault(key, ((), A, B, C))
        choices += 1
    assert set(cert) == set(parts(n, 2))

    # Label the hub 0 and number each leg consecutively from hub to tip.
    adj = [set() for _ in range(n)]
    arms = []
    start = 1
    for k in lengths:
        arm = list(range(start, start + k))
        arms.append(arm)
        for u, v in zip([0] + arm[:-1], arm):
            adj[u].add(v)
            adj[v].add(u)
        start += k
    vertices = set(range(n))
    all_types = parts(n, 1)
    for t in all_types:
        ones = t.count(1)
        if ones == n:
            blocks = [{v} for v in vertices]
        else:
            merged = t[ones:-1] + (t[-1] + ones,)
            center = {0}
            blocks = [center]
            for arm, sizes in zip(arms, cert[merged]):
                end = len(arm)
                for k in sizes:
                    blocks.append(set(arm[end-k:end]))
                    end -= k
                center.update(arm[:end])
            target = next(b for b in blocks if len(b) == merged[-1])
            for _ in range(ones):
                leaf = min(v for v in target if len(adj[v] & target) == 1)
                target.remove(leaf)
                blocks.append({leaf})

        assert tuple(sorted(map(len, blocks))) == t and set.union(*blocks) == vertices
        # An induced subgraph of a tree is a forest: |E| = |V|-1 iff connected.
        assert all(sum(len(adj[v] & b) for v in b) == 2*(len(b)-1) for b in blocks)

    sample = {15: (4,)*4 + (5,)*3, 16: (2,)*16, 21: (4,)*8 + (5,)}[c]
    alloc = cert[sample]
    print("legs", lengths, "tip allocations", choices, "singleton-free types", len(cert),
          "all types with verified vertex blocks", len(all_types))
    print("sample", sample, "hub", n - sum(map(sum, alloc)), "tip blocks by leg", alloc)
```

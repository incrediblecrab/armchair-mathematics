```python
from itertools import combinations, product
from collections import Counter

# Four disjoint anchors, k=6. Three cops can occupy any three anchors,
# then change which anchor is empty in a single cop turn. Safe robber
# positions are necessarily fixed triples, one symbol in each occupied
# block. Test how often even one private trace per block survives P6.
A = tuple(7 << (3*i) for i in range(4))
digits = tuple(product(range(3), repeat=2))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def path6(adj):
    def extend(v, allowed, left):
        opts = adj[v] & allowed
        if left == 1:
            return bool(opts)
        rem = allowed & ~adj[v]
        for w in bits(opts):
            if extend(w, rem, left-1):
                return True
        return False
    full = (1 << len(adj))-1
    return any(extend(v, full ^ (1 << v), 5) for v in range(len(adj)))

def anchor_kernel(adj, classes):
    live = classes[:]
    while True:
        new = [sum(1 << v for v in bits(m)
                   if all(j == i or adj[v] & n for j,n in enumerate(live)))
               for i,m in enumerate(live)]
        if new == live:
            return all(new)
        live = new

def symbols(t):
    return tuple(bits(t))

# Modulo independent translations of the three symbols in each block:
# three private traces use each block, so fix the first use at zero.
# This commutes with the simultaneous shift in any specified blocks.
for s in (4,3,2,1,0):
    cnt = Counter()
    example = {}
    for cols in product(digits, repeat=4):
        rows = [[0]*4 for _ in range(4)]
        for j, offsets in enumerate(cols):
            for i, d in zip((i for i in range(4) if i != j), (0,)+offsets):
                rows[i][j] = d
        V = list(A)
        classes = []
        for i in range(4):
            orbit = sorted({sum(1 << (3*j + (rows[i][j] + h*(j<s))%3)
                                for j in range(4) if i != j) for h in range(3)})
            classes.append(((1<<len(orbit))-1) << len(V))
            V.extend(orbit)
        adj = [sum(1<<j for j,y in enumerate(V) if not x&y) for x in V]
        if path6(adj):
            status = "induced_P6"
        elif anchor_kernel(adj, classes):
            status = "P6_free_anchor_switch_evasion"
        else:
            status = "P6_free_no_anchor_switch_evasion_in_core"
        cnt[status] += 1
        example.setdefault(status, [symbols(v) for v in V[4:]])
    assert sum(cnt.values()) == 9**4
    print("shifted blocks:", s, "normalized seed tuples:", dict(cnt), flush=True)
    for k in example:
        if k == "P6_free_anchor_switch_evasion":
            print("  surviving fixed traces (anonymous Venn counts all zero):",example[k],flush=True)
```

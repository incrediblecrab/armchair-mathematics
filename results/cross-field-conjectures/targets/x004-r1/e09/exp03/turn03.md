```python
# Test a stronger obstruction for the same three-lap hypothesis:
# can an allocation-changing path reach ANY simultaneous relabeling?
from itertools import permutations, combinations
from random import Random

def rr(s):
    left = (1 << len(s[0])) - 1
    first = 0
    pos = [0, 0]
    for turn in range(len(s[0])):
        i = turn & 1
        while not (left & (1 << s[i][pos[i]])):
            pos[i] += 1
        bit = 1 << s[i][pos[i]]
        left ^= bit
        if not i:
            first |= bit
    return first

def swap(s, i, j):
    r = list(s[i])
    r[j], r[j+1] = r[j+1], r[j]
    return (s[0], tuple(r)) if i else (tuple(r), s[1])

def signature(s):
    n = len(s[0])
    below = [[0]*n for _ in (0, 1)]
    for i, r in enumerate(s):
        mask = 0
        for x in reversed(r):
            below[i][x] = mask
            mask |= 1 << x
    d = [(a & b).bit_count() for a, b in zip(*below)]
    orders = []
    for i, r in enumerate(s):
        order = []
        for x in reversed(r):
            # Number of k in 1..d[x] with (n-1-k) mod 2 = i.
            digit = (d[x] + ((n-1-i) & 1)) // 2
            assert 0 <= digit <= len(order)
            order.insert(len(order)-digit, x)
        orders.append(tuple(order))
    return tuple(orders)

def check_edges(s):
    old, sig = rr(s), signature(s)
    changed = 0
    for i in (0, 1):
        for j in range(len(s[0])-1):
            q = swap(s, i, j)
            if rr(q) != old:
                new_sig = signature(q)
                assert new_sig == sig, (s, i, j, q, sig, new_sig)
                changed += 1
    return changed

for n in range(2, 9):
    ident = tuple(range(n))
    tested = changed = 0
    for r in permutations(ident):
        changed += check_edges((ident, r))
        tested += 2*(n-1)
    print("m", n, "directed cuts", tested, "allocation-changing", changed,
          "signature violations", 0, flush=True)

n = 12
ident = tuple(range(n))
rng = Random(315)
truths = set()
while len(truths) < 128:
    truths.add(tuple(rng.sample(ident, n)))
entries = changed = targets = bounded = 0
for r in sorted(truths):
    truth = (ident, r)
    tops = tuple(tuple(sum(1 << x for x in t[:h]) for h in range(1,n)) for t in truth)
    found = {truth}
    layer = {truth}
    for _ in range(2):
        nxt = set()
        for s in layer:
            old = rr(s)
            for i in (0,1):
                for j in range(n-1):
                    q = swap(s,i,j)
                    new = rr(q)
                    if any((1-2*i)*((new & t).bit_count()-(old & t).bit_count()) > 0
                           for t in tops[i]):
                        nxt.add(q)
        layer = nxt - found
        found.update(layer)
    for s in found:
        entries += 1
        changed += check_edges(s)
        sig = signature(s)
        for tri in combinations(ident,3):
            narrow = all(max(map(t.index,tri))-min(map(t.index,tri)) in (3,4) for t in s)
            for a,b,c in (tri,(tri[0],tri[2],tri[1])):
                p = list(ident)
                p[a],p[b],p[c] = b,c,a
                def rot(profile):
                    return tuple(tuple(p[x] for x in t) for t in profile)
                target_sig = signature(rot(s))
                assert target_sig == rot(sig)
                assert all(target_sig[i] != sig[i] for i in (0,1))
                targets += 1
                bounded += int(narrow)
print("m 12 distinct truth/entries", entries, "directed cuts", 22*entries,
      "allocation-changing", changed, "signature violations", 0)
print("oriented three-cycle targets distinguished", targets,
      "including span-3-or-4 targets", bounded)
```

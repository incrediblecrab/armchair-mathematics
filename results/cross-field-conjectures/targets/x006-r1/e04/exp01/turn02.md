```python
from functools import cache
from itertools import permutations, product

# Independently replay the closure using all fair recipient maps of each
# short word: no packed integers, skyline pruning, or incremental deficits.
agents = range(3)
letters = range(6)
cols = tuple(tuple((1 if k < 3 else -1) * (1 + (i == k % 3))
                   for i in agents) for k in letters)

@cache
def states(w):
    out = set()
    for a in product(agents, repeat=len(w)):
        state = ((0, 0),) * 3
        for t in range(1, len(w) + 1):
            rows = []
            for i in agents:
                own = [cols[w[j]][i] for j in range(t) if a[j] == i]
                outside = [cols[w[j]][i] for j in range(t) if a[j] != i]
                d = sum(outside) - 2 * sum(own)
                r = max([0] + outside + [-u for u in own])
                rows.append((d, r))
            if any(d > 3*r for d, r in rows):
                break
            state = tuple(rows)
        else:
            out.add(state)
    return frozenset(out)

def covers(new, ref):
    return all(any(all(d <= e and r >= s
                       for (d, r), (e, s) in zip(x, y)) for x in new)
               for y in ref)

def name(w):
    return ''.join('ABCabc'[k] for k in w) or '-'

refs = {states(()): ()}
layer = [()]
reps = [()]
for depth in range(1, 4):
    nxt = []
    for p in layer:
        for k in letters:
            w = p + (k,)
            f = states(w)
            assert f, name(w)
            if any(covers(f, ref) for ref in refs):
                continue
            nxt.append(w)
            for perm in permutations(agents):
                v = tuple(3 * (h // 3) + perm[h % 3] for h in w)
                refs.setdefault(states(v), v)
    print("depth", depth, "new representatives", [name(w) for w in nxt])
    reps.extend(nxt)
    layer = nxt
assert not layer

# For each of the ten labeled references and each of the six possible next
# columns, verify a cover directly. Print the table up to agent relabeling.
ordered = sorted(refs.values(), key=lambda w: (len(w), w))
table = {}
for p in ordered:
    targets = []
    for k in letters:
        f = states(p + (k,))
        target = next(q for q in ordered if covers(f, states(q)))
        targets.append(name(target))
    table[p] = targets
print("letters A B C = goods, a b c = chores; letter selects the high row")
print("reference | covering target after A B C a b c")
for p in reps:
    print(name(p), "|", *table[p])
print("all", len(ordered) * 6, "labeled transitions certified;",
      "reference state counts", [(name(p), len(states(p))) for p in reps])
```

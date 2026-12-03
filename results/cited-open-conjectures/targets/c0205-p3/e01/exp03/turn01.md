```python
from itertools import combinations
from collections import Counter
import random

# Start with the complete loopless petal. Any sparser strongly 3-connected
# starting template can be reached by scanning its missing arcs first.
V = range(11)
H, L, R = set(range(3)), set(range(3, 7)), set(range(7, 11))
E = [(x, y) for x in V for y in V if x != y and not (x in H and y in H)]
bit = [1 << x for x in V]
ALL = (1 << 11) - 1
members = [tuple(x for x in V if a & bit[x]) for a in range(ALL + 1)]
pairs = {(x, y): [bit[i] | bit[j] for i, j in combinations(
    (v for v in V if v not in (x, y)), 2)] for x, y in E}

def separator(out, inc, x, y):
    # xy is already absent. A separator must contain every common
    # intermediate vertex of a two-arc path.
    a, z = out[x], inc[y]
    if a.bit_count() <= 2:
        return a
    if z.bit_count() <= 2:
        return z
    common = a & z
    if common.bit_count() >= 3:
        return None
    for s in pairs[x, y]:
        if common & ~s:
            continue
        target = z & ~s
        front = a & ~s
        seen = front | s | bit[x]
        while front:
            nxt = 0
            for u in members[front]:
                nxt |= out[u]
            if nxt & target:
                break
            front = nxt & ~seen
            seen |= front
        else:
            return s
    return None

def trial(mode, seed):
    rng = random.Random(seed)
    order = E.copy()
    rng.shuffle(order)
    if mode.startswith("cut"):
        # With hubs 0,1 removed, plant a unique crossing L+{2} -> R.
        tail, head = rng.choice(sorted(L)), rng.choice(sorted(R))
        crossing = {(x, y) for x in L | {2} for y in R} - {(tail, head)}
    else:
        crossing = set()
    noise = {e: rng.random() for e in order}
    def priority(e):
        x, y = e
        both_low = x in R and y in L
        both_high = x not in R and y not in L
        bias = (2 * both_low + both_high) if mode.endswith("biased") else 0
        return (e not in crossing, noise[e] - 0.8 * bias)
    order.sort(key=priority)
    out = [ALL ^ b for b in bit]
    inc = out.copy()
    cert = {}
    for x, y in order:
        out[x] ^= bit[y]
        inc[y] ^= bit[x]
        s = separator(out, inc, x, y)
        if s is not None:
            cert[x, y] = s
            out[x] |= bit[y]
            inc[y] |= bit[x]
    joint = [v for v in V if v not in H and
             out[v].bit_count() == inc[v].bit_count() == 3]
    return len(joint), joint, out, inc, cert

best = 9
for mode in ("uniform", "cut-uniform", "biased", "cut-biased"):
    hist = Counter()
    for seed in range(2500):
        b, joint, out, inc, cert = trial(mode, seed)
        hist[b] += 1
        if b < best:
            best = b
            print("record", b, "joint", joint, "mode", mode, "seed", seed,
                  "local outgoing masks (hub clique included)", out, flush=True)
            bestdata = (mode, seed, out, inc, cert)
        if b == 0:
            break
    print(mode, "histogram", sorted(hist.items()), flush=True)
    if best == 0:
        break

mode, seed, out, inc, cert = bestdata
print("best mode/seed", mode, seed, "nonhub (in,out)",
      [(inc[v].bit_count(), out[v].bit_count()) for v in range(3, 11)])
print("hub (in,out) per copy excluding clique",
      [(inc[v].bit_count()-2, out[v].bit_count()-2) for v in range(3)])
print("canonical deletion order: lexicographic E minus retained arcs, then",
      "retained arcs in the following order; cuts are valid at rejection:")
print([(e, members[s]) for e, s in sorted(cert.items())])
```

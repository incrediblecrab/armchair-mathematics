```python
from itertools import combinations
from collections import Counter

N, M = 1024, 512
words = list(combinations(range(11), 7))
cycles = [[(sign * pow(3, i, N)) % N for i in range(256)] for sign in (1, -1)]
assert len(set(cycles[0]) | set(cycles[1])) == M
assert all(3 * c[-1] % N == c[0] for c in cycles)

def layer(cycle, word):
    U = {t for i, t in enumerate(cycle) if i % 11 in word}
    J = sum(1 << ((t - 1) // 2) for t in U)
    forbidden = {((2*t) % N) // 2 for t in U if (3*t) % N in U}
    B = sum(1 << k for k in forbidden)
    return J, len(U), B

plus, minus = [[layer(c, w) for w in words] for c in cycles]
logged_odd_min = dict(zip(range(321, 329), (22, 23, 23, 23, 23, 24, 24, 25)))
stats = {}
survivors = []
active_hist = Counter()

for ip, (P, p, Bp) in enumerate(plus):
    for im, (Q, q, Bq) in enumerate(minus):
        o = p + q
        e = 641 - o
        f = (Bp | Bq).bit_count()
        s = stats.setdefault(o, dict(pairs=0, capacity=0, min_f=257, max_f=0,
                                     max_odd=None, max_unsigned=None,
                                     min_signed_deficit=None, pass_logged_odd=0,
                                     pass_direct=0, pass_both=0))
        s["pairs"] += 1
        s["min_f"] = min(s["min_f"], f)
        s["max_f"] = max(s["max_f"], f)
        if M - f < e:
            continue
        s["capacity"] += 1
        J = P | Q
        wrap = J | (J << M)
        steps = [k for k in range(1, 257)
                 if not (J & (wrap >> k) & (wrap >> (2*k)))]
        odd = sum(k % 2 for k in steps)
        signed = 2*len(steps) - (256 in steps)
        active_hist[odd, len(steps)] += 1

        # All f bans hit odd even-layer indices. Thus v >= e-(256-f)
        # even indices must be selected. E and the doubling preimage of E
        # then overlap in at least e+2v-512 indices, each a forced active step.
        signed_needed = e + 2*(e - 256 + f) - M
        deficit = signed_needed - signed
        for key, val, op in (("max_odd", odd, max), ("max_unsigned", len(steps), max),
                             ("min_signed_deficit", deficit, min)):
            s[key] = val if s[key] is None else op(s[key], val)
        logged_ok = odd >= logged_odd_min[o]
        direct_ok = deficit <= 0
        s["pass_logged_odd"] += logged_ok
        s["pass_direct"] += direct_ok
        if logged_ok and direct_ok:
            s["pass_both"] += 1
            survivors.append((words[ip], words[im], o, f, steps))

assert sum(s["pairs"] for s in stats.values()) == 108900
for o in sorted(stats):
    print("odds", o, stats[o])
print("capacity survivors by (odd unsigned active, total unsigned active):",
      sorted(active_hist.items()))
print("completion instances:", len(survivors), "first three:", survivors[:3])
```

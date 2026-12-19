```python
from collections import Counter, defaultdict
from sympy import primerange
import numpy as np

# Exclude whole classes of u, for every r, by testing the cleared
# polynomials on ALL of F_p, including residues where a denominator vanishes.
WMAX, L = 64, 2520
families = defaultdict(list)

def generate(ds=(), w=0):
    if len(ds) == 4:
        ss = [0]
        for d in ds:
            ss += [s+d for s in ss]
        families[w].append((ds, np.array(ss), np.array([(-1)**(s % 2) for s in ss])))
        return
    for d in range(w+1+w%2, WMAX-w+1, 2):
        generate(ds+(d,), w+d)

generate()
full = (1 << L)-1
live = {ds: full for cases in families.values() for ds, _, _ in cases}
primes = []
for p in primerange(WMAX+1, 4097):
    x = 1
    for t in range(1, 31):
        x = x*4096 % p
        if x == 1:
            if L % t == 0:
                primes.append((t, p))
            break
primes.sort()
print("width limit", WMAX, "families", len(live), "period", L,
      "available primes", len(primes), flush=True)

used = []
for t, p in primes:
    if not any(live.values()):
        break
    used.append(p)
    R = np.arange(p, dtype=np.int64)
    masks = [sum(1 << u for u in range(b, L, t)) for b in range(t)]
    m = 7
    removed = 0
    for b, mask in enumerate(masks):
        if any(v & mask for v in live.values()):
            prefix = [np.ones(p, dtype=np.int64)]
            for s in range(WMAX):
                prefix.append(prefix[-1]*(m-R-s) % p)
            for w, cases in families.items():
                # At R=m, the first numerator factor vanishes, and D
                # vanishes too if -2m mod p lies in [1,w].
                if 1 <= (-2*m) % p <= w or not any(live[ds] & mask for ds, _, _ in cases):
                    continue
                basis = np.empty((w+1, p), dtype=np.int64)
                suffix = np.ones(p, dtype=np.int64)
                for s in range(w, -1, -1):
                    basis[s] = prefix[s]*suffix % p
                    suffix = suffix*(m+R+s) % p
                for ds, ss, signs in cases:
                    if not live[ds] & mask:
                        continue
                    a = basis[ss]*signs[:, None]
                    roots0 = np.flatnonzero(a.sum(axis=0) % p == 0)
                    if len(roots0):
                        b2 = (a[:, roots0]*(roots0[None, :] + ss[:, None])**2).sum(axis=0) % p
                        if np.any(b2 == 0):
                            continue
                    removed += (live[ds] & mask).bit_count()
                    live[ds] &= ~mask
        m = ((m+1)*4096-1) % p
    if removed:
        print("p", p, "period", t, "removed family-classes", removed,
              "entire families ruled out so far", sum(v == 0 for v in live.values()), flush=True)

print("primes used", used)
print("histogram: #surviving u classes mod L -> #stride quadruples",
      sorted(Counter(v.bit_count() for v in live.values()).items()))
print("by width: W, fully excluded for all r and u, total",
      [(w, sum(live[ds] == 0 for ds, _, _ in cs), len(cs))
       for w, cs in sorted(families.items())])
for ds, v in [(ds, v) for ds, v in live.items() if v][:6]:
    print("unresolved", ds, "class count", v.bit_count(),
          "first classes", [u for u in range(L) if v >> u & 1][:20])
```

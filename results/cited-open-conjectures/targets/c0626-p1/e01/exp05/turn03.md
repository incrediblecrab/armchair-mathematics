```python
from itertools import combinations_with_replacement
import numpy as np

# Test arbitrary nearest-neighbor site words and arbitrary w simultaneously.
# A certificate of positivity need only use two indices at each site if w
# is taken, or three at one site and two elsewhere if w is omitted.
pairs = list(combinations_with_replacement(range(3), 2))
s = (1, 1, -1, -1)
bits = (1 << np.arange(9)).reshape(3, 3)
def enc(R):
    return np.sum((R != 0) * bits, axis=(-2, -1)).astype(np.int32)
U = ((np.arange(512)[:, None, None] & bits) != 0).astype(np.int32)
mul = enc(U[:, None] @ U[None, :])
diag = int(enc(np.eye(3, dtype=int)))

letters = {}
for p in pairs:
    for q in pairs:
        b = p + q
        R = np.zeros((4, 3, 3), dtype=int)
        for mask in range(16):
            d = mask.bit_count()
            if d not in (2, 3):
                continue
            J = [j for j in range(4) if (mask >> j) & 1]
            R[d, -sum(s[j] for j in J) % 3, sum(b[j] for j in J) % 3] = 1
        for w in range(3):
            key = (int(enc(R[2])), int(enc(R[3])),
                   int(enc(np.roll(R[2], -w, axis=0))))
            letters.setdefault(key, (b, w))
keys = list(letters)
A, B, C = np.array(keys, dtype=np.int32).T

# State X,Y,Z: all-two relation without w, exactly one three without w,
# all-two relation with the coordinate shifts for w. Boolean matrix
# composition retains exactly the support of indexed subset counts.
def advance(states):
    x = (states >> 18)[:, None]
    y = ((states >> 9) & 511)[:, None]
    z = (states & 511)[:, None]
    return (mul[x, A] << 18) | ((mul[y, A] | mul[x, B]) << 9) | mul[z, C]

layers = [np.array([(diag << 18) | diag], dtype=np.int32)]
print("distinct letters:", len(keys))
for r in range(1, 25):
    prev = layers[-1]
    chunks = [np.unique(advance(prev[i:i+4096]))
              for i in range(0, prev.size, 4096)]
    cur = np.unique(np.concatenate(chunks))
    no_core = (((cur >> 9) & diag) == 0)
    no_repair = ((cur & diag) == 0)
    bad = cur[no_core & no_repair]
    print("r, states, no restricted core witness, neither witness:",
          r, cur.size, int(no_core.sum()), bad.size, flush=True)
    if bad.size and r in (1, 7, 16):
        target = int(bad[0])
        path = []
        for old in reversed(layers):
            for i in range(0, old.size, 4096):
                hits = np.argwhere(advance(old[i:i+4096]) == target)
                if hits.size:
                    j, k = map(int, hits[0])
                    path.append(letters[keys[k]])
                    target = int(old[i+j])
                    break
            else:
                raise AssertionError("unreachable predecessor")
        print("first restricted miss (b_i,w_i):", path[::-1])
    repeat = next((i for i, old in enumerate(layers)
                   if np.array_equal(cur, old)), None)
    if repeat is not None:
        print("exact reachable-layer preperiod, period:", repeat, r-repeat)
        break
    layers.append(cur)
    if cur.size > 400000:
        print("state cap reached; no closure claim")
        break
```

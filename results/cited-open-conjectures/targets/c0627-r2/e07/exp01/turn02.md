```python
import itertools, math, time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

work = Path("/tmp/egz11_al2b04h_")
R = np.load(work / "eleven.npy")
misses = np.load(work / "misses.npy")
assert R.shape == (74855, 5) and misses.shape == (21, 2)
start = time.monotonic()

# A -1 miss means all exact deficit patterns of total 3 with no entry 3.
# A marked miss means the entire deficit is concentrated at that coordinate.
cases = defaultdict(set)
for i, j in misses.tolist():
    if j >= 0:
        cases[i].add((j, j, j))
    else:
        cases[i].update(t for t in itertools.combinations_with_replacement(range(11), 3)
                        if t[0] != t[2])
assert sum(map(len, cases.values())) == 295
print("exact deficit cases per reduced kernel:",
      [(R[i].tolist(), len(cases[i])) for i in sorted(cases)], flush=True)

powers = 3 ** np.arange(5)
V = (np.arange(243)[:, None] // powers % 3).astype(np.int16)
directions = [a for a in V[1:] if a[np.flatnonzero(a)[0]] == 1]
assert len(directions) == 121
# Every normalized lift has extra barycentric rows P=P0+3D, D*1=0 mod 3.
# For fixed a, the shift -aD ranges over this entire 5-space.
H = np.column_stack((V, -V.sum(1) % 3)).astype(np.int16)
certs, remaining = [], []
hist = Counter()
for i, triples in sorted(cases.items()):
    Q = V[R[i]]
    P0 = np.column_stack((Q, (1 - Q.sum(1)) % 9)).astype(np.int16)
    todo = {t: tuple((j, 8-d) for j,d in Counter(t).items()) for t in sorted(triples)}
    for number, a in enumerate(directions, 1):
        z = a + 3*V
        base = (-z @ P0) % 9
        head = (base[None, :, :] + 3*H[:, None, :]) % 9
        plus = np.concatenate((head, np.broadcast_to(z, (243,243,5))), axis=2)
        X = np.concatenate((plus, (-plus) % 9), axis=1)
        lengths = X.sum(2)
        assert not np.any(lengths % 9)
        L = lengths == 45
        if not L.any(1).all():
            continue
        tests = {(j,c): X[:,:,j] <= c for cond in todo.values() for j,c in cond}
        for t, cond in list(todo.items()):
            ok = L.copy()
            for jc in cond:
                ok &= tests[jc]
            least = int(ok.sum(1).min())
            if least:
                certs.append((i, *t, int(a @ powers), least))
                hist[number] += 1
                del todo[t]
        if not todo:
            break
    remaining.extend((i, *t) for t in todo)
    print("extra codes, settled, remaining, last direction tried:",
          R[i].tolist(), len(triples)-len(todo), len(todo), number, flush=True)

np.save(work / "direction_certificates.npy", np.array(certs, dtype=np.int32).reshape(-1,6))
np.save(work / "direction_misses.npy", np.array(remaining, dtype=np.int32).reshape(-1,4))
print("first covering direction histogram:", sorted(hist.items()))
print("certified / unresolved:", len(certs), len(remaining))
print("minimum number of distinct feasible residues over certified cases and shifts:",
      min((row[-1] for row in certs), default=None))
print("remaining (extra codes, three deficit locations):",
      [(R[i].tolist(), (u,v,w)) for i,u,v,w in remaining[:15]])
print("seconds:", round(time.monotonic()-start,1), flush=True)
```

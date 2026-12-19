```python
import itertools as it
import pickle
import time
from collections import Counter
from pathlib import Path
import numpy as np

work = Path("/home/runner/work/_temp/w/k6caps-j7wrolab")
with (work/"catalog.pkl").open("rb") as f:
    rows, orders, records = pickle.load(f)
t0 = time.monotonic()
R = np.array(rows, dtype=np.int32)
p4 = 4**np.arange(10, dtype=np.int32)
p12 = 12**np.arange(5, dtype=np.int32)
N = 12**5
LOOK = np.full(4**10, -1, dtype=np.int32)
orbit = np.full(N, -1, dtype=np.int32)
def codes(a):
    p, e = a[:, :5], a[:, 5:]
    return (3*p + e - (e > p)) @ p12
for perm in it.permutations(range(4)):
    a = np.array(perm, dtype=np.int32)[R]
    LOOK[a @ p4] = np.arange(len(R))
    orbit[codes(a)] = np.arange(len(R))
assert np.all(orbit >= 0)
take = []
for q in orders:
    inv = list(np.argsort(q))
    take.append(LOOK[R[:, inv + [5+j for j in inv]] @ p4])
take = np.array(take)
assert np.all(take >= 0) and np.all(take[0] == np.arange(len(R)))

def big(b):
    return int.from_bytes(np.packbits(b, bitorder="little").tobytes(), "little")
def small(b):
    return np.unpackbits(np.frombuffer(b.to_bytes((len(R)+7)//8, "little"), dtype=np.uint8),
                         bitorder="little")[:len(R)]

pools = [dict(), dict()]
for h, (n, edges, ports, mono, mixed, tab) in enumerate(records):
    a = np.packbits(small(tab)[take], axis=1, bitorder="little")
    for j in range(len(orders)):
        k = bool(mixed & (1 << j))
        if mono or k:
            b = int.from_bytes(a[j].tobytes(), "little")
            if mono:
                pools[0].setdefault(b, (h,j))
            if k:
                pools[1].setdefault(b, (h,j))

def minimize(pool):
    out = []
    arr = list(pool)
    arr.sort(key=int.bit_count)
    # First use a few necessary row tests to narrow the possible supersets.
    A = np.vstack([small(b) for b in arr])
    freq = A.sum(axis=0)
    inv = [big(x) for x in A.T]
    alive = (1 << len(arr))-1
    for i, b in enumerate(arr):
        if not ((alive >> i) & 1):
            continue
        out.append((b, pool[b]))
        alive ^= 1 << i
        ix = np.flatnonzero(A[i])
        rare = ix[np.argsort(freq[ix], kind="stable")[:64]]
        maybe = alive
        for r in rare:
            maybe &= inv[r]
            if not maybe:
                break
        while maybe:
            v = maybe & -maybe
            j = v.bit_length()-1
            if arr[j] & b == b:
                alive ^= v
            maybe ^= v
    return out

mins = []
common = []
for label, pool in zip(("mono","mixed"), pools):
    ms = minimize(pool)
    mins.append(ms)
    b = (1 << len(R))-1
    for x, _ in ms:
        b &= x
    common.append(b)
    print(label, "ordered distinct / minimal / common rows", len(pool), len(ms), b.bit_count(),
          "minima by representative order", dict(Counter(records[h][0] for _,(h,j) in ms)),
          "common by distinct port colours", dict(Counter(len(set(rows[j][:5]))
          for j in range(len(R)) if (b >> j)&1)), flush=True)
pent = next(r[5] for r in records if r[0] == 5)
with (work/"min.pkl").open("wb") as f:
    pickle.dump((mins, common, pent), f, protocol=5)
np.save(work/"orbit.npy", orbit)
np.save(work/"canonicalcodes.npy", codes(R))

solvercode = '''
import numpy as np
from random import Random
from functools import lru_cache

N = 12**5
orbit = np.load(work/"orbit.npy")
cc = np.load(work/"canonicalcodes.npy")
ix = np.arange(N)
def big(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def expand(b):
    a = np.unpackbits(np.frombuffer(b.to_bytes(1297,"little"),dtype=np.uint8),bitorder="little")
    return big(a[orbit])
canonmask = big(np.isin(ix, cc))
masks = [[big((ix//(12**j))%12 == k) for k in range(12)] for j in range(5)]
rev = [3*e+p-int(p>e) for p in range(4) for e in range(4) if p!=e]
def network(mixed):
    if mixed:
        return [[5]+[(i+d)%5 for d in (1,2,3,4)] for i in range(5)] + [list(range(5))]
    return [[j for j in range(6) if j!=i] for i in range(6)]
def solve(tabs, mixed, limit=50000, seed=0):
    # tabs are already expanded, indexed by five labelled directed pairs.
    adj = network(mixed)
    rng = Random(seed)
    trials = 0
    def dfs(dom, left, out):
        nonlocal trials
        if not left:
            return tuple(out)
        s = min(left, key=lambda i: dom[i].bit_count())
        left = [i for i in left if i!=s]
        x = dom[s]
        if len(left)==5:
            x &= canonmask
        while x:
            trials += 1
            if trials > limit:
                raise TimeoutError
            # Randomly rotate the scan once per node when requested.
            if seed and x==((dom[s]&canonmask) if len(left)==5 else dom[s]):
                cut = rng.randrange(N)
                y = x >> cut
                if y:
                    v = ((y & -y) << cut)
                else:
                    v = x & -x
            else:
                v = x & -x
            x ^= v
            code = v.bit_length()-1
            out[s] = code
            ds = dom[:]
            for j,t in enumerate(adj[s]):
                if t in left:
                    k = code//(12**j)%12
                    ds[t] &= masks[adj[t].index(s)][rev[k]]
                    if not ds[t]:
                        break
            else:
                ans = dfs(ds,left,out)
                if ans is not None:
                    return ans
        return None
    try:
        ans = dfs(list(tabs),list(range(6)),[-1]*6)
    except TimeoutError:
        return "limit", trials
    if ans is not None:
        assert all((tabs[i] >> code)&1 for i,code in enumerate(ans))
        for i in range(6):
            for j,t in enumerate(adj[i]):
                assert rev[ans[i]//12**j%12] == ans[t]//12**adj[t].index(i)%12
    return ans,trials
'''
(work/"solver.py").write_text(solvercode)
exec(solvercode)
for mixed in (False,True):
    tabs = ([common[0]]*6 if not mixed else [common[1]]*5+[pent])
    ans,nodes = solve(list(map(expand,tabs)), mixed, limit=30000)
    print("intersection simultaneous choice", "mixed" if mixed else "mono", ans, "row trials", nodes)
print("elapsed", round(time.monotonic()-t0,2))
```

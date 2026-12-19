```python
from pathlib import Path
import sys, pickle, shutil
root = Path("/tmp/sixred_udjb_ohx")
sys.path.insert(0, str(root))
seeds = pickle.loads((root/"seeds.pkl").read_bytes())
src = r'''
from itertools import permutations
from collections import defaultdict, Counter

P = list(permutations(range(6)))
images = [tuple(sum(1 << p[i] for i in range(6) if x >> i & 1)
                for x in range(64)) for p in P]

def shape(A):
    D,O = A
    return (tuple(sorted(sum(1<<i for i in g) for g in D)),
            tuple(sorted(set(sum(O,())))))

def renamed(S,m):
    return tuple(tuple(sorted(m[x] for x in side)) for side in S)

def catalog(seeds):
    buckets = defaultdict(list)
    cache = {}
    for j,A in enumerate(seeds):
        s = shape(A)
        if s not in cache:
            orb = {renamed(s,m) for m in images}
            t = min(orb)
            cache.update(dict.fromkeys(orb,t))
        buckets[cache[s]].append(j)
    return dict(buckets)

def covers(S):
    # Every red-red vertex goes on exactly one blue. On one blue these
    # vertices have disjoint red supports. Generate unlabeled blue blocks.
    dirs,vs = S
    vs = sorted(vs, key=lambda x:(-x.bit_count(),x))
    d = [sum(v>>r&1 for v in vs) for r in range(6)]
    lo,hi = max(6,2+max(d)), min(12,len(vs))
    if lo>hi:
        return
    used, parts = [], []
    def rec(k):
        n = len(used)
        if n+len(vs)-k < lo:
            return
        if k==len(vs):
            yield tuple(parts), tuple(used)
            return
        v = vs[k]
        for j in range(n):
            if not used[j]&v:
                old = parts[j]
                parts[j] |= 1<<k
                used[j] |= v
                yield from rec(k+1)
                used[j] ^= v
                parts[j] = old
        if n<hi:
            used.append(v)
            parts.append(1<<k)
            yield from rec(k+1)
            parts.pop()
            used.pop()
    yield from rec(0)

def forced_classes(used):
    # If two blues have no mutually unused red, they must be parallel.
    n=len(used)
    c=[1<<i for i in range(n)]
    for i,x in enumerate(used):
        for j in range(i):
            if x|used[j]==63 and c[i]!=c[j]:
                t=c[i]|c[j]
                if t.bit_count()>4:
                    return None
                for k in range(i+1):
                    if t>>k&1:
                        c[k]=t
    return tuple(sorted(set(c)))
'''
(root/"inc.py").write_text(src)
import inc
B = inc.catalog(seeds)
(root/"buckets.pkl").write_bytes(pickle.dumps(B))
print("red incidence types grouped by finite vertices:", sorted(inc.Counter(len(v) for d,v in B).items()))
print("compiler:",shutil.which("g++"))
# Pilot only the largest and the smallest shape(s); no oriented type is
# discarded by the unoriented first pass.
import time
Smax = max(B,key=lambda s:len(s[1]))
for S in [min(B,key=lambda s:len(s[1])), Smax]:
    start=time.monotonic()
    count=inc.Counter()
    survive=inc.Counter()
    for parts,U in inc.covers(S):
        n=len(U)
        count[n]+=1
        if inc.forced_classes(U) is not None:
            survive[n]+=1
    print("shape",S,"covers",sorted(count.items()),"parallel filter",sorted(survive.items()),
          "seconds",round(time.monotonic()-start,2),flush=True)
```

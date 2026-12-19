```python
import json, tempfile
from pathlib import Path

src = Path("/tmp/rooted_triple_types_ru0bmmy5.json")
module = r'''
from itertools import combinations, permutations
from functools import lru_cache
import json
from pathlib import Path

src = Path("/tmp/rooted_triple_types_ru0bmmy5.json")
T = json.loads(src.read_text())

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def normalize(s, i, j):
    allbits = 0
    for v in s:
        allbits |= v
    order = [*bits(s[i]), *bits(s[j]), *bits(allbits & ~(s[i]|s[j]))]
    mp = {v: 1 << k for k,v in enumerate(order)}
    a = tuple(sum(mp[k] for k in bits(v)) for v in s)
    assert a[i] == 7 and a[j] == 56
    return a, len(order)

def adjacency(vertices):
    return tuple(sum(1 << j for j,w in enumerate(vertices) if not v&w)
                 for v in vertices)

def has_p6(vertices):
    adj = adjacency(vertices)
    def extend(v, allowed, n):
        choices = adj[v] & allowed
        if n == 5:
            return bool(choices)
        nxt = allowed & ~adj[v]
        while choices:
            b = choices & -choices
            choices ^= b
            if extend(b.bit_length()-1, nxt, n+1):
                return True
        return False
    full = (1 << len(vertices))-1
    return any(extend(i, full ^ (1<<i), 1) for i in range(len(vertices)))

@lru_cache(None)
def side_images(t):
    images = set()
    for a,b in [(range(3),range(3,6)), (range(3,6),range(3))]:
        for p in permutations(a):
            for q in permutations(b):
                mp = p+q
                images.add(tuple(sorted((v & ~63) |
                           sum(1 << mp[i] for i in bits(v & 63)) for v in T[t][2:])))
    return sorted(images)

def placements(t, q, reused):
    k = max(T[t]).bit_length()-6
    if reused > min(k, q-6):
        return
    for sub in combinations(range(k), reused):
        for old in permutations(range(6,q), reused):
            mp = dict(zip(sub, old))
            fresh = iter(range(q, q+k-reused))
            imgs = [1 << (mp[h] if h in mp else next(fresh)) for h in range(k)]
            for ring in side_images(t):
                yield tuple((v & 63) | (imgs[v.bit_length()-7] if v >= 64 else 0)
                            for v in ring)

def edge_tasks():
    for h,s in enumerate(T):
        for i,j in combinations(range(len(s)),2):
            if s[i] & s[j] == 0:
                yield h,i,j

def check(s,ring):
    vs = tuple(dict.fromkeys((*s,*ring)))
    return not has_p6(vs)
'''
mod = src.with_suffix(".py")
mod.write_text(module)
exec(compile(module, str(mod), "exec"))

from collections import Counter
from time import monotonic
start = monotonic()
c4 = [t for t,s in enumerate(T) if len(s)==6]
print("C4 side images by type:", [len(side_images(t)) for t in c4], flush=True)

@lru_cache(None)
def fresh_c4(q):
    return [(t,ring) for t in c4 for ring in placements(t,q,0)]

cert, pending = [], []
attempts = 0
for h,i,j in edge_tasks():
    if (i,j) == (0,1):
        cert.append([h,i,j,h,T[h][2:]])
        continue
    s,q = normalize(T[h],i,j)
    for t,ring in fresh_c4(q):
        attempts += 1
        if check(s,ring):
            cert.append([h,i,j,t,ring])
            break
    else:
        pending.append([h,i,j])

src.with_suffix(".work.json").write_text(json.dumps([cert,pending]))
print("edges:", len(cert)+len(pending), "certified:", len(cert),
      "pending:", len(pending), "unions tried:", attempts)
print("pending by source hole length:", sorted(Counter(len(T[h])-2 for h,i,j in pending).items()))
print("seconds:", round(monotonic()-start,2))
```

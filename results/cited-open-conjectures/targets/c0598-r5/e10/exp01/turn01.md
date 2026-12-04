```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import tempfile, pathlib, sys, time

work = pathlib.Path(tempfile.mkdtemp(prefix="biclique23_"))
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache

A, B = (0, 1), (2, 3, 4)
shore = ((0, 1), (2, 3), (2, 4), (3, 4))
pairs = tuple(combinations(range(5), 2))
group = tuple(a+b for a in permutations(A) for b in permutations(B))

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def add(H, m):
    n = len(H)
    return tuple(v | (((m >> i) & 1) << n) for i,v in enumerate(H)) + (m,)

def graph(s, p):
    H = [0]*10
    edges = list(product(A,B)) + [(i,5+i) for i in range(5)]
    edges += [shore[j] for j in bits(s)]
    edges += [(5+i,5+j) for j0 in bits(p) for i,j in [pairs[j0]]]
    for i,j in edges:
        H[i] |= 1<<j
        H[j] |= 1<<i
    return tuple(H)

def no6(H):
    def dfs(v, free, length):
        if length == 6:
            return False
        return all(dfs(w, free & ~H[v] & ~(1<<v), length+1)
                   for w in bits(free & H[v]))
    full = (1<<len(H))-1
    return all(dfs(v, full ^ (1<<v), 1) for v in range(len(H)))

def transform(g, edges):
    dest = [edges.index(tuple(sorted((g[i],g[j])))) for i,j in edges]
    return [sum(1<<dest[k] for k in bits(m)) for m in range(1<<len(edges))]

def seeds():
    ts = [(transform(g,shore),transform(g,pairs)) for g in group]
    for s in range(16):
        for p in range(1024):
            orbit = {(u[s],v[p]) for u,v in ts}
            if (s,p) == min(orbit):
                H = graph(s,p)
                if no6(H):
                    yield s,p,len(orbit),H

# table[e] lists exactly the neighborhoods on five labeled vertices
# that turn their internal edge mask e into an induced P6.
table = {}
for path in permutations(range(6)):
    if path[0] > path[-1]:
        continue
    E = {tuple(sorted(ij)) for ij in zip(path,path[1:])}
    e = sum(1<<j for j,ij in enumerate(pairs) if ij in E)
    m = sum(1<<i for i in range(5) if (i,5) in E)
    table.setdefault(e,set()).add(m)
table = {e:tuple(sorted(ms)) for e,ms in table.items()}
assert sum(map(len,table.values())) == 360

@lru_cache(None)
def cols(n):
    M = 1<<n
    full = (1<<M)-1
    return tuple((full//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(maxsize=50000)
def forbidden(n, S, patterns):
    c = cols(n)
    out = 0
    for m in patterns:
        t = (1<<(1<<n))-1
        for j,i in enumerate(S):
            t &= c[i] if m & (1<<j) else ~c[i]
        out |= t
    return out

@lru_cache(None)
def fives(n, last):
    ss = (tuple(S)+(n-1,) for S in combinations(range(n-1),4)) if last else combinations(range(n),5)
    return [(S,tuple((S[i],1<<S[j]) for i,j in pairs)) for S in ss]

def types(H, base=None):
    n = len(H)
    if base is None:
        c = cols(n)
        t = c[0]|c[1]|c[2]|c[3]|c[4]
    else:
        t = base | (base << (1<<(n-1)))
    for S,tests in fives(n, base is not None):
        e = sum(1<<k for k,(i,b) in enumerate(tests) if H[i]&b)
        pat = table.get(e)
        if pat:
            t &= ~forbidden(n,S,pat)
    return t

def moves(H,C):
    return sorted({tuple(sorted(d)) for d in product(*(bits(H[i]|(1<<i)) for i in C))})

# Reply indices 0..n-1 mean named vertices, including passing.
# Index n+m means a fresh vertex with exact neighborhood mask m on H.
def options(H,t,r,ds):
    n = len(H)
    c = cols(n)
    touch = [(v|(1<<i)) | (c[i]<<n) for i,v in enumerate(H)]
    possible = (H[r]|(1<<r)) | ((t & c[r])<<n)
    return [possible & ~(touch[a]|touch[b]|touch[d]) for a,b,d in ds]
'''
(work/"core23.py").write_text(src)
sys.path.insert(0,str(work))
from core23 import *

start = time.monotonic()
ss = list(seeds())
print("helper directory:", work, flush=True)
print("seed reps / labeled:", len(ss), sum(x[2] for x in ss))
print("shore mask : [reps, labeled]")
for s in sorted({x[0] for x in ss}):
    part = [x for x in ss if x[0]==s]
    print(s,len(part),sum(x[2] for x in part))
print(flush=True)

# Exact one-turn necessary conditions in arbitrary P6-free extensions.
# All three pair switches are tested from the very same robber start.
switches = [(0,1,b) for b in B]
tot = Counter()
byshore = {}
done = 0
for s,p,w,H in ss:
    if time.monotonic()-start > 245:
        break
    t = types(H)
    if done == 0:
        assert all(bool(t & (1<<m)) == (bool(m&31) and no6(add(H,m))) for m in range(1024))
    ds = moves(H,B)
    assert all(d in ds for d in switches)
    ordered = switches + [d for d in ds if d not in switches]
    possible_fresh = t & ~(cols(10)[2]|cols(10)[3]|cols(10)[4])
    roots = [(H,t,i) for i in range(10) if not ((H[i]|(1<<i)) & 28)]
    for m in bits(possible_fresh):
        J = add(H,m)
        roots.append((J,types(J,t),10))
    local = Counter()
    for J,tt,r in roots:
        opt = options(J,tt,r,ordered)
        kind = "named" if r<10 else "fresh"
        local["starts_"+kind] += 1
        if all(opt[:3]):
            local["pass_pairs_"+kind] += 1
        if all(opt):
            local["pass_all_"+kind] += 1
    local["seeds"] = 1
    local["seeds_with_start_after_all"] = int(bool(local["pass_all_named"]+local["pass_all_fresh"]))
    tot.update(local)
    byshore.setdefault(s,Counter()).update(local)
    done += 1

print("processed seed reps:",done,"of",len(ss),"; cutoff seeds unresolved:",len(ss)-done)
print("one-turn root counts (unweighted, before symmetry reduction of starts):",dict(tot))
print("shore : processed seeds, seeds with a surviving start, surviving named/fresh starts")
for s,d in sorted(byshore.items()):
    print(s,d["seeds"],d["seeds_with_start_after_all"],d["pass_all_named"],d["pass_all_fresh"])
print("elapsed seconds:",round(time.monotonic()-start,2))
```

```python
from pathlib import Path
import tempfile, json, itertools, collections, time
import numpy as np

work = Path(tempfile.mkdtemp(prefix="p6-parked-", dir="."))
print("artifact directory:", work, flush=True)

lib = r'''
import itertools
from functools import lru_cache
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def extend(g, s):
    n = len(g)
    return tuple(a | (((s >> i) & 1) << n) for i,a in enumerate(g)) + (s,)

def connected(g):
    seen = 1
    fringe = 1
    while fringe:
        i = next(bits(fringe))
        fringe ^= 1 << i
        fringe |= g[i] & ~seen
        seen |= g[i]
    return seen == (1 << len(g)) - 1

def pathcounts(g, k=6):
    counts = [0] * k
    def dfs(u, blocked, depth):
        counts[depth-1] += 1
        if depth < k:
            for w in bits(g[u] & ~blocked):
                dfs(w, blocked | g[u] | (1 << u), depth+1)
    for u in range(len(g)):
        dfs(u, 1 << u, 1)
    assert all(c % 2 == 0 for c in counts[1:])
    return [counts[0]] + [c//2 for c in counts[1:]]

def edgecode(edges, m):
    pairs = itertools.combinations(range(m), 2)
    return sum(1 << j for j,p in enumerate(pairs) if p in edges)

# On five old vertices, tabulate exactly those traces of a new vertex
# which make the six vertices an induced path. Separately tabulate the
# obstruction v-x-a-b-c-d when v has only neighbor x in the partial graph.
def pattern_tables():
    six, leaf = {}, {}
    for p in itertools.permutations(range(6)):
        if p[0] > p[-1]:
            continue
        es = {tuple(sorted(e)) for e in zip(p,p[1:])}
        code = edgecode(es, 5)
        s = sum(1 << i for i in range(5) if (i,5) in es)
        six.setdefault(code,set()).add(s)
    for p in itertools.permutations(range(4)):
        es = {tuple(sorted(e)) for e in zip(p,p[1:])}
        leaf.setdefault(edgecode(es,4),set()).add(1 << p[0])
    return six, leaf

SIX, LEAF = pattern_tables()

@lru_cache(None)
def truth_columns(n):
    allm = (1 << (1 << n)) - 1
    yes = []
    for i in range(n):
        h = 1 << i
        yes.append((((1 << h)-1) << h) * (allm // ((1 << (2*h))-1)))
    return allm, yes

@lru_cache(maxsize=40000)
def box(n, q, b):
    allm, yes = truth_columns(n)
    out = allm
    for j,u in enumerate(q):
        out &= yes[u] if b & (1 << j) else allm ^ yes[u]
    return out

@lru_cache(None)
def selectors(n,m):
    return [(q,tuple(itertools.combinations(q,2)))
            for q in itertools.combinations(range(n),m)]

def extension_masks(g, rooted=False):
    n = len(g)
    ok = truth_columns(n)[0]
    for m,tab in ([(4,LEAF),(5,SIX)] if rooted else [(5,SIX)]):
        for q,pairs in selectors(n,m):
            code = sum(((g[u] >> v) & 1) << j for j,(u,v) in enumerate(pairs))
            for b in tab.get(code,()):
                ok &= ~box(n,q,b)
    return bits(ok)

# Greatest fixed point, indexed by ordered placements. np.take followed
# by AND along successive cop axes is universal quantification over the
# Cartesian product of their closed neighborhoods, not alternating turns.
def game(g, h, k, full=False):
    n = len(g)
    zone = (1 << h)-1
    closed = [s | (1 << i) for i,s in enumerate(g)]
    moves = [list(bits(s)) for s in closed]
    T = np.full((n,)*k, zone, dtype=np.uint32)
    forbidden = np.array([s & zone for s in closed], dtype=np.uint32)
    for axis in range(k):
        shape = [1]*k
        shape[axis] = n
        T &= ~forbidden.reshape(shape)
    tabs = []
    for start in range(0,h,8):
        tab = [0]*256
        for b in range(1,256):
            lo = b & -b
            i = start + lo.bit_length()-1
            tab[b] = tab[b^lo] | ((closed[i] & zone) if i<h else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    depth = 0
    while True:
        if not full and not np.all(T):
            z = tuple(map(int,np.unravel_index(int(np.argmin(T)),T.shape)))
            return False, depth, z
        U = np.zeros_like(T)
        for j,tab in enumerate(tabs):
            U |= tab[(T >> (8*j)) & 255]
        for axis in range(k):
            a = np.moveaxis(U,axis,0)
            b = np.empty_like(a)
            for i,ns in enumerate(moves):
                b[i] = np.bitwise_and.reduce(a[ns],axis=0)
            U = np.moveaxis(b,0,axis)
        U &= T
        if np.array_equal(U,T):
            win = bool(np.all(T))
            return win, depth, T if full else None
        T = U
        depth += 1
'''

(work / "engine.py").write_text(lib)
exec(lib)

# The first tranche is exhaustive for residuals on 10, 11 or 12
# vertices that CONTAIN an induced Petersen graph. A failed game or a
# disconnected intermediate extension must not prune a larger residual.
pairs = list(itertools.combinations(range(5),2))
P = tuple(sum(1 << j for j,b in enumerate(pairs) if set(a).isdisjoint(b))
          for a in pairs)
perms = [[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
         for p in itertools.permutations(range(5))]
images = [tuple(sum(1 << p[i] for i in bits(s)) for p in perms)
          for s in range(1024)]
one = list(extension_masks(P))
reps = [s for s in one if min(images[s]) == s]
assert pathcounts(P)[-1] == 0
assert game(P,10,2)[0] and not game(P,10,3)[0]
# Independent DFS check of the extension-mask implementation on all
# 1,024 labeled Petersen extensions, including the rooted obstruction.
for rooted in (False,True):
    fast = set(extension_masks(P,rooted))
    for s in range(1024):
        g = extend(P,s)
        if rooted:
            g = extend(g,1 << 10)
        assert (s in fast) == (pathcounts(g)[-1] == 0), (rooted,s)
print("control: Petersen P1..P6 =", pathcounts(P),
      "P6-free extension traces =", len(one), "trace orbits =", len(reps),
      flush=True)

def residuals():
    yield (), P
    for s in reps:
        yield (s,), extend(P,s)
    for s in reps:
        g = extend(P,s)
        for t in extension_masks(g):
            b = t & 1023
            # Canonical under S5 on the distinguished Petersen and
            # interchange of the two extra vertices.
            if s > min(images[b]):
                continue
            key = min((min(x,y),max(x,y)) for x,y in zip(images[s],images[b]))
            if (s,b) == key:
                yield (s,t), extend(g,t)

def duplicated_completion(g, s, n, m):
    # m independent copies of x; a clique of true copies of v;
    # every x sees that clique and exactly trace s in R.
    h = len(g)
    out = g
    for _ in range(m):
        out = extend(out,s)
    for _ in range(n-h-m):
        out = extend(out,((1 << len(out))-1) ^ ((1 << h)-1))
    return out

ledger = collections.defaultdict(collections.Counter)
live = []
started = time.monotonic()
with (work/"petersen-branches.jsonl").open("x") as f, \
     (work/"completed.jsonl").open("x") as completed:
    for label,g in residuals():
        h = len(g)
        cnt = ledger[h]
        cnt["distinguished_residuals"] += 1
        if not connected(g):
            continue
        cnt["connected"] += 1
        if not game(g,h,2)[0]:
            continue
        cnt["resists_two_internally"] += 1
        record = {"extension":label,"R":g,"n22":[],"n23":[]}
        for s in extension_masks(g,True):
            if not s:
                continue
            dmin = max(1+s.bit_count(),
                       max(a.bit_count()+((s>>i)&1) for i,a in enumerate(g)))
            orders = [n for n in (22,23) if dmin <= n-h-1]
            if not orders:
                continue
            partial = extend(extend(g,s),1 << h)
            evades,depth,placement = game(partial,h,2)
            for n in orders:
                cnt[f"{n}_eligible_single_traces"] += 1
                cnt[f"{n}_surviving_single_traces"] += int(evades)
                record[f"n{n}"].append([s,evades,depth,placement])
            if not evades:
                continue
            live.append((label,s,orders))
            for n in orders:
                for m in range(1,n-h):
                    G = duplicated_completion(g,s,n,m)
                    v = h+m
                    if G[v].bit_count() != max(a.bit_count() for a in G):
                        continue
                    assert connected(G)
                    pc = pathcounts(G)
                    assert pc[-1] == 0
                    parked,_,_ = game(G,h,2)
                    assert parked
                    free,dep,T = game(G,n,3,full=True)
                    out = dict(n=n,adjacency=G,v=v,R=list(range(h)),
                               paths=pc,unrestricted_evasion=free,depth=dep)
                    if free:
                        out["placement_trap"] = [
                            [C,int(T[C])] for C in
                            itertools.combinations_with_replacement(range(n),3)]
                    completed.write(json.dumps(out)+"\n")
                    completed.flush()
                    cnt[f"{n}_verified_parked_failures"] += 1
                    cnt[f"{n}_unrestricted_failures"] += int(free)
                    print("completed witness:", label,s,n,m,out["paths"],
                          "unrestricted three-cop evasion:",free,flush=True)
        f.write(json.dumps(record)+"\n")
        f.flush()
print("counts (presentations distinguish the Petersen copy):",
      json.dumps(ledger,sort_keys=True))
print("surviving rooted traces (extension masks, trace, eligible orders):",live)
print("elapsed seconds:",round(time.monotonic()-started,2))
```

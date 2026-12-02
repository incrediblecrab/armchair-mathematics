```python
from pathlib import Path
import gzip, json, hashlib, math
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

work = Path("heavy15_vc4mom6r")
with gzip.open(work / "orbits.jsonl.gz", "rb") as f:
    data = f.read()
assert hashlib.sha256(data).hexdigest() == "23e282c6e5718954a5dc5a46208ac666383aa240ad3b1ab57327f0062861d52a"
records = [json.loads(line) for line in data.splitlines()]
ALL = (1 << 11) - 1
survivors = [r for r in records if r[4] >= 0 and (r[4] | r[5]) == ALL]
assert len(survivors) == 56

# Independent labelled count: choose the component containing the first
# labelled vertex, then its labelled bipartite tree, then the remaining forest.
@lru_cache(None)
def labelled(y, x, c):
    if not c:
        return int(y == x == 0)
    if y+x < c:
        return 0
    ans = 0
    for a in range(y+1):
        for b in range(x+1):
            if a+b == 0 or (y and not a) or (not y and not b):
                continue
            trees = 1 if a+b == 1 else a**(b-1)*b**(a-1) if a*b else 0
            ways = (math.comb(y-1,a-1)*math.comb(x,b) if y
                    else math.comb(x-1,b-1))
            ans += ways*trees*labelled(y-a,x-b,c-1)
    return ans
assert sum(r[2] for r in records) == labelled(8,7,4)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

flowstats = Counter()

# Side 0 uses Y arcs; side 1 uses the transpose of the X interior.
# Column sums 2/3 with total 3n-3 encode exactly three matched vertices.
# Row sums on X plus heavy degrees are 4/5 with total 29, hence one 5.
@lru_cache(120000)
def completion(side, deg, allowed):
    n = len(deg)
    F = 3*n-3
    lo = tuple(max(0,4-d) for d in deg)
    hi = tuple(min(4+side-d, m.bit_count()) for d,m in zip(deg,allowed))
    colcap = tuple(sum((m>>j)&1 for m in allowed) for j in range(n))
    if (any(h<l for l,h in zip(lo,hi)) or not sum(lo)<=F<=sum(hi)
            or min(colcap)<2 or sum(min(3,c) for c in colcap)<F):
        flowstats["local_reject"] += 1
        return None
    s,t,ss,tt = range(2*n,2*n+4)
    cap = np.zeros((tt+1,tt+1),dtype=np.int32)
    bal = [0]*(tt+1)
    def edge(u,v,l,h):
        cap[u,v] = h-l
        bal[u] -= l
        bal[v] += l
    for i,m in enumerate(allowed):
        edge(s,i,lo[i],hi[i])
        for j in bits(m):
            edge(i,n+j,0,1)
    for j in range(n):
        edge(n+j,t,2,3)
    edge(t,s,F,F)
    need = sum(max(v,0) for v in bal)
    for i,v in enumerate(bal):
        if v>0:
            cap[ss,i] = v
        elif v<0:
            cap[i,tt] = -v
    f = maximum_flow(csr_matrix(cap),ss,tt)
    mat = f.flow.toarray()
    if int(f.flow_value) != need:
        residual = cap-mat
        reach = [ss]
        seen = {ss}
        for u in reach:
            for v in np.flatnonzero(residual[u]>0):
                if v not in seen:
                    seen.add(v)
                    reach.append(v)
        other = sorted(set(range(tt+1))-seen)
        cut = int(cap[np.ix_(reach,other)].sum())
        assert tt not in seen and cut == int(f.flow_value) < need
        flowstats["verified_cut_reject"] += 1
        return None
    rows = tuple(sum(1<<j for j in range(n) if mat[i,n+j]==1) for i in range(n))
    rd = [m.bit_count()+d for m,d in zip(rows,deg)]
    cd = [sum((m>>j)&1 for m in rows) for j in range(n)]
    assert all(not(m & ~a) and not(m>>i&1) for i,(m,a) in enumerate(zip(rows,allowed)))
    assert sorted(cd)==[2]*3+[3]*(n-3)
    assert sorted(rd)==([4]*n if not side else [4]*(n-1)+[5])
    flowstats["verified_completion"] += 1
    return rows

def patterns(side, rows, eid):
    n = len(rows)
    full = (1<<n)-1
    base = tuple(full^(1<<i) for i in range(n))
    deg = tuple(m.bit_count() for m in rows)
    pats = {}
    for u in range(1,full+1):
        hit = twice = 0
        for i in bits(u):
            twice |= hit & rows[i]
            hit |= rows[i]
        unique = hit & ~twice
        b = 3-hit.bit_count()
        if not unique or b<0:
            continue
        mark = 0
        for i in bits(u):
            for j in bits(rows[i]&unique):
                mark |= 1<<eid[i,j]
        ext = tuple(bits(full^u))
        for B in combinations(ext,min(b,len(ext))):
            dest = u | sum(1<<j for j in B)
            a = tuple(m & dest if u>>i&1 else m for i,m in enumerate(base))
            if a not in pats and completion(side,deg,a) is None:
                continue
            pats[a] = pats.get(a,0) | mark
    union = 0
    for mark in pats.values():
        union |= mark
    return base, deg, list(pats.items()), union

def solve(rec):
    part,rows,wt,charge,oldy,oldx = rec
    rev = [sum(1<<i for i,m in enumerate(rows) if m>>j&1) for j in range(7)]
    edges = [(i,j) for i,m in enumerate(rows) for j in bits(m)]
    ids = {e:i for i,e in enumerate(edges)}
    sides = [patterns(0,rows,ids), patterns(1,rev,{(j,i):e for (i,j),e in ids.items()})]
    assert [s[3] for s in sides] == [oldy,oldx]
    base = tuple(s[0] for s in sides)
    deg = tuple(s[1] for s in sides)
    opts = [[] for _ in edges]
    for side in range(2):
        for a,mark in sides[side][2]:
            for e in bits(mark):
                opts[e].append((side,a,mark))
    stats = Counter()
    leaves = Counter()
    audit = hashlib.sha256()
    def event(*v):
        audit.update((json.dumps(v,separators=(",",":"))+"\n").encode())
    @lru_cache(None)
    def dfs(ay,ax,covered):
        state = (ay,ax)
        stats["nodes"] += 1
        if covered == ALL:
            stats["full_cover"] += 1
            return tuple(completion(s,deg[s],state[s]) for s in range(2))
        best = None
        pivot = None
        for e in sorted(bits(ALL^covered),key=lambda e:(len(opts[e]),e)):
            valid = {}
            for side,p,mark in opts[e]:
                a = tuple(m&v for m,v in zip(state[side],p))
                if completion(side,deg[side],a) is None:
                    continue
                key = (side,a)
                valid[key] = valid.get(key,0) | mark
            if not valid:
                stats["empty_pivot"] += 1
                leaves[e] += 1
                event("dead",ay,ax,covered,e)
                return None
            if best is None or len(valid)<len(best):
                pivot,best = e,valid
        stats["branches"] += len(best)
        event("split",ay,ax,covered,pivot,len(best))
        for (side,a),mark in sorted(best.items(),key=lambda z:(-(z[1]&~covered).bit_count(),z[0])):
            ans = dfs(ay if side else a,a if side else ax,covered|mark)
            if ans is not None:
                return ans
        return None
    ans = dfs(*base,0)
    return [rows,charge,wt,[len(s[2]) for s in sides],dict(stats),
            sorted(leaves.items()),audit.hexdigest(),ans]

totals = Counter()
by_charge = Counter()
out = []
for r in survivors:
    row = solve(r)
    out.append(row)
    totals.update(row[4])
    by_charge[(row[1],row[-1] is not None)] += 1
raw = "".join(json.dumps(r,separators=(",",":"))+"\n" for r in out).encode()
(work / "joint_flow.jsonl").write_bytes(raw)
print("independent labelled forest count",labelled(8,7,4))
print("joint-cover orbit counts (component-charge-pass, has joint cover)",sorted(by_charge.items()))
print("DFS",dict(totals),"flow certificates",dict(flowstats),"cache",completion.cache_info())
print("joint-flow manifest sha256",hashlib.sha256(raw).hexdigest())
print("joint survivors: [Y heavy rows, component-charge-pass, first Y interior and transposed X interior]")
for row in out:
    if row[-1] is not None:
        print(row[0], row[1], row[-1])
```

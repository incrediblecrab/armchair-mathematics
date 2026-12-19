```python
from collections import Counter

N = 14
def simple(p, s):
    a, b, c = p
    if s == 0: return (-a, b+a, c+2*a)
    if s == 1: return (a+b, -b, c+2*b)
    return (a+c, b+c, -c)

# Left action on the Dynkin labels of a regular dominant weight.
pts = [(1, 1, 1)]
idx = {pts[0]: 0}
word, L, parent, first, left = [""], [0], [-1], [-1], []
for p, point in enumerate(pts):
    row = []
    if L[p] < N:
        for s in range(3):
            v = simple(point, s)
            if v not in idx:
                idx[v] = len(pts)
                pts.append(v)
                word.append("abc"[s]+word[p])
                L.append(L[p]+1)
                parent.append(p)
                first.append(s)
            row.append(idx[v])
    left.append(row)

def act(w, p=0):
    for c in reversed(w):
        p = left[p]["abc".index(c)]
    return p

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    return sum(1 << x for x in set(xs))

# Strong exchange: deleting one letter, without requiring the result
# to be reduced, gives exactly the downward reflection neighbors.
n = len(pts)
down, covers, ideal, up = [[] for _ in pts], [[] for _ in pts], [1]*n, [0]*n
for v in range(1, n):
    s, p = first[v], parent[v]
    down[v] = [p]+[left[u][s] for u in down[p]]
    assert len(set(down[v])) == L[v] and all(L[u] < L[v] for u in down[v])
    covers[v] = [u for u in down[v] if L[u]+1 == L[v]]
    m = 1 << v
    for u in covers[v]:
        m |= ideal[u]
    ideal[v] = m
    for u in down[v]:
        up[u] |= 1 << v

def name(v): return word[v] or "e"

hs = [h for h in range(n) if L[h] <= 3
      and all(L[act(g,h)] > L[h] for g in ("a","cbc"))]
specs = []
for h in hs:
    lev = [(h,)]
    for r in range(1,6):
        prev = lev[-1]
        lev.append((act("a",prev[-1]),act("cbc",prev[0])))
    assert len(set(sum(lev,()))) == 11
    for k in (2,3,4):
        S = set(sum(lev[:k+1],()))
        edges = [(y,z) for r in range(k % 2,k,2) for y in lev[r]
                 for j in range(r+1,k+1,2) for z in lev[j]]
        assert all((up[y] >> z) & 1 for y,z in edges)
        specs.append((h,k,lev,mask(lev[k]),mask(lev[k+1]),S,edges))

seed = act("cab"*3+"c")
assert L[seed] == 10
stats = {k:Counter() for k in (2,3,4)}
signs = {k:Counter() for k in stats}
zero_edges = {k:Counter() for k in stats}
extdiff = {k:Counter() for k in stats}
best, examples = {}, {}
retained_tops, starts, hits = set(), set(), set()
seed_seen = False

def record(key, score, data):
    if key not in best or score < best[key]:
        best[key], examples[key] = score, data

for w,M in enumerate(ideal):
    cache = {}
    def deg(v):
        if v not in cache:
            cache[v] = L[v] + (up[v] & M).bit_count()
        return cache[v]
    for h,k,lev,need,exclude,S,edges in specs:
        if M & need != need or M & exclude:
            continue
        assert M & mask(S) == mask(S)
        st = stats[k]
        retained_tops.add(w)
        st["retained_slices"] += 1
        flags = set()
        if w == seed and h == 0:
            seed_seen = True
            print("SEED", "length",L[w],"ideal size",M.bit_count(),"k",k,
                  "levels as (word,slice degree,full degree)",
                  [[(name(v),k+int(r%2 != k%2),deg(v)) for v in level]
                   for r,level in enumerate(lev[:k+1])])
        for y,z in edges:
            dy,dz = deg(y),deg(z)
            assert dy >= L[w] and dz >= L[w]
            delta = dz-dy
            signs[k][(delta>0)-(delta<0)] += 1
            extdiff[k][delta-1] += 1
            if delta > 0:
                flags.add("slices_with_ambient_rise")
            if dy != L[w]:
                continue
            zero_edges[k][dz-L[w]] += 1
            flags.add("slices_with_zero_source")
            if dz == dy:
                continue
            flags.add("slices_with_zero_to_positive")
            record(("rise",k),(L[w],w,h,y,z),
                   (name(w),name(h),name(y),name(z),dy,dz,dy-k,dz-(k+1)))
            for x in covers[y]:
                if x in S:
                    continue
                st["outside_cover_paths"] += 1
                dx = deg(x)
                if dx != L[w]:
                    continue
                flags.add("slices_reaching_zero_start")
                st["zero_start_paths"] += 1
                starts.add((w,x))
                star = list(bits(up[x] & M))
                detectors = [v for v in star if deg(v)>L[w]]
                assert len(star) == L[w]-L[x] and z not in star
                if not detectors:
                    st["hit_paths"] += 1
                    hits.add((w,x))
                record(("start",k),(len(detectors),L[w],w,x,h,y,z),
                       dict(w=name(w),h=name(h),k=k,x=name(x),y=name(y),z=name(z),
                            degrees_xyz=(dx,dy,dz),upward_star=[(name(v),deg(v)) for v in star],
                            outside_yz=(dy-k,dz-k-1)))
        st.update(flags)

assert seed_seen
print("SPHERES",[L.count(r) for r in range(N+1)],"MINIMA",[name(h) for h in hs])
for k in stats:
    print("k",k,dict(stats[k]),"ambient change sign (-1,0,+1)",dict(sorted(signs[k].items())),
          "target defects from zero sources",dict(sorted(zero_edges[k].items())),
          "external degree changes",dict(sorted(extdiff[k].items())))
    if ("rise",k) in examples:
        print("first rise (w,h,y,z,dy,dz,Ey,Ez)",examples["rise",k])
    if ("start",k) in examples:
        print("fewest detectors",examples["start",k])
print("Distinct retained tops",len(retained_tops),"distinct (w,x) zero starts",len(starts),
      "distinct hits",len(hits))
```

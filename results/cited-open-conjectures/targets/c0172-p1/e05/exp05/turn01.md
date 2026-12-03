```python
from itertools import product
from functools import lru_cache

C = range(4)
I = range(5)
bit = (1, 2, 4, 8)
def mask(xs):
    m = 0
    for x in xs:
        m |= bit[x]
    return m

words = [w for w in product(C, repeat=5)
         if all(w[i] != w[(i+1)%5] for i in I)]
sym = [tuple((a+s*i)%5 for i in I) for s in (1, -1) for a in I]

@lru_cache(None)
def normalization(w):
    order = list(dict.fromkeys(w))
    assert len(order) >= 3
    order += [c for c in C if c not in order]
    p = tuple(order.index(c) for c in C)
    return tuple(p[c] for c in w), tuple(
        mask(p[c] for c in C if b & bit[c]) for b in range(16))

ids, states = {}, []
def intern(w, m):
    w, p = normalization(tuple(w))
    m = tuple(p[b] for b in m)
    # Keep an actual representative. Masks already seeing three colors
    # are continuation-equivalent; no existing neighbor is ever removed.
    key = w, tuple(15 if b.bit_count() >= 3 else b for b in m)
    if key not in ids:
        ids[key] = len(states)
        states.append((w, m))
    return ids[key]

def members(t):
    while t:
        b = t & -t
        yield b.bit_length()-1
        t ^= b

root = 0
wheel = []
for w in words:
    for h in C:
        if h in w:
            continue
        g = [next(c for c in C if c not in (h,w[i],w[(i+1)%5]))
             for i in I]
        assert mask(w+tuple(g)).bit_count() >= 3
        m = [mask((h,w[i-1],w[(i+1)%5],g[i-1],g[i])) for i in I]
        assert min(b.bit_count() for b in m) >= 3
        root |= 1 << intern(w,m)
        wheel.append(w)

def arc_indices(k):
    return tuple((k+i)%5 for i in I)

@lru_cache(None)
def end(j,k):
    w,m = states[j]
    a,b,c,d,e = arc_indices(k)
    if min(mask(w[i] for i in arc).bit_count()
           for arc in ((a,b,c),(d,e,a))) < 3:
        return False
    for x,y in product(C,repeat=2):
        add = (bit[x]|bit[y], bit[x], bit[x], bit[y], bit[y])
        if all((m[i]|z).bit_count() >= 3
               for i,z in zip((a,b,c,d,e),add)):
            return True
    return False

cal = [w for w in wheel if end(intern(w,(15,)*5),0)]
print("calibration", len(wheel),len(cal),
      sorted({normalization(w)[0] for w in cal}),flush=True)
assert len(wheel)==120 and len(cal)==24
assert all(w[1]==w[3] and w[2]==w[4] and len(set(w[:3]))==3 for w in cal)

# A transfer certificate common to every optional guard mask:
# all optional triangular faces are rainbow, but the mask on every
# new rim vertex is computed WITHOUT relying on any optional guard.
# All capped degrees are 3: a new band vertex has its spoke and two
# rim neighbors, and each arc tip has three distinct neighbors.
@lru_cache(None)
def band_options(w,f):
    old_for_new = [{i} for i in I]
    for i in I:
        j = (i+1)%5
        if f>>i & 1:
            old_for_new[i].add(j)
        else:
            old_for_new[j].add(i)
    new_for_old = [[j for j in I if i in old_for_new[j]] for i in I]
    oldcols = [mask(w[i] for i in ns) for ns in old_for_new]
    out = []
    for z in words:
        if any(oldcols[i] & bit[z[i]] for i in I):
            continue
        m = [oldcols[i] | bit[z[i-1]] | bit[z[(i+1)%5]] for i in I]
        add = tuple(mask(z[j] for j in js) for js in new_for_old)
        out.append((add,1 << intern(z,m)))
    return out

@lru_cache(None)
def image(j,op):
    w,m = states[j]
    tab = 0
    if op < 32:
        for add,target in band_options(w,op):
            if all((u|v).bit_count() >= 3 for u,v in zip(m,add)):
                tab |= target
        return tab
    a,b,c,d,e = arc_indices(op-32)
    l,r = mask((w[a],w[b],w[c])), mask((w[d],w[e],w[a]))
    for x,y in product(C,repeat=2):
        if (l & bit[x]) or (r & bit[y]):
            continue
        if min((m[b]|bit[x]).bit_count(),(m[e]|bit[y]).bit_count()) < 3:
            continue
        z,n = list(w),list(m)
        z[b],z[e] = x,y
        n[b],n[e] = l,r  # No star test at a tip that stays on the rim.
        n[a] |= bit[x]|bit[y]
        n[c] |= bit[x]
        n[d] |= bit[y]
        tab |= 1 << intern(z,n)
    return tab

@lru_cache(None)
def symbit(j,g):
    w,m = states[j]
    return 1 << intern(tuple(w[i] for i in sym[g]),tuple(m[i] for i in sym[g]))

def orbit(t):
    js = list(members(t))
    ans = []
    for g in range(10):
        u = 0
        for j in js:
            u |= symbit(j,g)
        ans.append(u)
    return set(ans)

def terminal_counts(t):
    js = list(members(t))
    return [len({states[j][0] for j in js if end(j,k)}) for k in I]

# Monotonicity: if a table contains a reachable smaller table (up to
# symmetry), every suffix certified for the smaller one works here.
# Only prune against tables at the same or a smaller depth.
known = set(orbit(root))
front = [(root,())]
for depth in range(1,5):
    raw = {}
    for t,path in front:
        js = list(members(t))
        for op in range(37):
            u = 0
            for j in js:
                u |= image(j,op)
            raw.setdefault(u,path+(op,))
    retained = []
    skipped = 0
    tight = None
    for t in sorted(raw,key=int.bit_count):
        if any(s & t == s for s in known):
            skipped += 1
            continue
        counts = terminal_counts(t)
        row = (min(counts),raw[t],counts,t.bit_count())
        if tight is None or row < tight:
            tight = row
        if not min(counts):
            print("RAINBOW CERTIFICATE INCONCLUSIVE: depth,path,terminal word-orbits,states",
                  depth,raw[t],counts,t.bit_count(),flush=True)
            break
        retained.append((t,raw[t]))
        known.update(orbit(t))
    else:
        print("depth,generated,distinct,subsumed,new,tight",
              depth,len(front)*37,len(raw),skipped,len(retained),tight,flush=True)
        front = retained
        if not front:
            print("closed at arbitrary depth",flush=True)
            break
        continue
    break
else:
    print("all depths 0..4 certified",flush=True)
```

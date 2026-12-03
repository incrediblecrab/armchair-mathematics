```python
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

def search(case):
    if case == "443":
        # Rows and columns indexed by a,b,c; m_ab=m_bc=4, m_ac=3.
        A = ((2,-1,-1), (-2,2,-2), (-1,-1,2))
    else:
        # m_ab=3, m_ac=m_bc=6.
        A = ((2,-1,-1), (-1,2,-1), (-3,-3,2))

    def step(v, j):
        t = v[j]
        return (v[0]-A[0][j]*t, v[1]-A[1][j]*t, v[2]-A[2][j]*t)

    # v=w^{-1}rho for strictly dominant rho. This identifies w faithfully,
    # and v[j]>0 iff appending j increases ambient length.
    rho = (1,1,1)
    ID = {rho: 0}
    states = [rho]
    right = [[-1]*3]
    parent, last, cut = [0], [0], [0,1]
    for h in range(20):
        for u in range(cut[h], cut[h+1]):
            v = states[u]
            for j in range(3):
                if v[j] <= 0:
                    continue
                a = step(v,j)
                t = ID.get(a)
                if t is None:
                    t = len(states)
                    ID[a] = t
                    states.append(a)
                    parent.append(u)
                    last.append(j)
                    right.append([-1]*3)
                right[u][j] = t
                right[t][j] = u
        cut.append(len(states))
    N = len(states)
    del states
    R = np.asarray(right, dtype=np.int32)
    del right
    par = np.asarray(parent, dtype=np.int32)
    letter = np.asarray(last, dtype=np.int8)
    del parent, last
    L = np.repeat(np.arange(21, dtype=np.int8), np.diff(cut))
    print("BALL", case, "shells", np.diff(cut).tolist(), flush=True)

    def word(v):
        a = []
        while v:
            a.append(int(letter[v]))
            v = int(par[v])
        return tuple(reversed(a))

    def text(a):
        return ''.join("abc"[j] for j in a) or "e"

    def name(v):
        return text(word(v))

    def elem(q):
        v = rho
        for j in q:
            v = step(v,j)
        return ID.get(v,-1)  # Final element, not intermediate prefixes, is bounded.

    def alt(r,s,n):
        return (r+s)*(n//2) + (r if n%2 else ())

    recipes = []
    stats = defaultdict(Counter)
    if case == "443":
        seen = set()
        for G in range(cut[4]):
            g = word(G)
            inv = g[::-1]
            pair = tuple(elem(g+(j,)+inv) for j in (0,1))
            if pair in seen:
                continue
            seen.add(pair)
            for P in range(cut[4]):
                p = word(P)
                def h(i,n):
                    return elem(g+alt((i,), (1-i,), n)+inv+p)
                orbit = [h(i,n) for n in (1,2,3) for i in (0,1)] + [h(0,4)]
                assert len(set([P]+orbit)) == 8 and -1 not in orbit
                if any(L[v] <= L[P] for v in orbit):
                    continue
                recipes.append(("finite-k3", (text(g),text(p)),
                                (h(0,3),h(1,3)), (h(0,4),),
                                ((h(0,1),h(0,2)), (h(1,1),h(0,2)))))
    r = (0,)
    s = (1,2,1) if case == "443" else (2,1,2)
    for P in range(cut[7]):
        p = word(P)
        rp, sp = elem(r+p), elem(s+p)
        # r,s are canonical simples here: both roots are positive, with
        # negative mutual pairing. Ascents at both characterize the minimum.
        if min(L[rp],L[sp]) <= L[P]:
            continue
        for k in ((2,4,6) if case == "443" else (2,)):
            recipes.append(("infinite-k"+str(k), (text(r),text(s),text(p)),
                            (elem(alt(r,s,k)+p), elem(alt(s,r,k)+p)),
                            (elem(alt(r,s,k+1)+p), elem(alt(s,r,k+1)+p)),
                            ((P,rp),(P,sp))))
    del ID

    # For a fixed reduced expression of v, its ell(v) single deletions
    # are precisely all downward reflection neighbors, even when the
    # resulting expression is not reduced.
    down = [np.empty((1,0), dtype=np.int32)]
    for h in range(1,21):
        lo,hi = cut[h:h+2]
        p = par[lo:hi]
        d = np.empty((hi-lo,h), dtype=np.int32)
        d[:,-1] = p
        if h > 1:
            d[:,:-1] = R[down[-1][p-cut[h-1]], letter[lo:hi,None]]
        assert np.all(d >= 0) and np.all(d < lo)
        down.append(d)

    # Exact upper cones of the arm endpoints, 64 endpoints per sweep.
    ends = sorted({v for _,_,a,b,_ in recipes for v in a+b if v >= 0})
    slots = {v: divmod(i,64) for i,v in enumerate(ends)}
    masks = np.zeros(((len(ends)+63)//64,N), dtype=np.uint64)
    for v,(j,b) in slots.items():
        masks[j,v] = np.uint64(1 << b)
    for row in masks:
        for h in range(1,21):
            out = row[cut[h]:cut[h+1]]
            for col in down[h].T:
                out |= row[col]

    def above(v):
        if v < 0:
            return False
        j,b = slots[v]
        return (masks[j] & np.uint64(1 << b)) != 0

    floor = 0 if case == "443" else 13
    active = L >= floor
    hits = defaultdict(list)
    for i,(tag,params,arms,bans,edges) in enumerate(recipes):
        st = stats[tag]
        st["parameters"] += 1
        good = active & above(arms[0]) & above(arms[1])
        st["both_arms"] += int(np.count_nonzero(good))
        for v in bans:
            good &= np.logical_not(above(v))
        tops = np.flatnonzero(good)
        st["truncated"] += len(tops)
        for w in tops:
            hits[int(w)].append(i)
    print("SLICES", case, "top_length", (floor,20), "distinct_tops", len(hits),
          {k:dict(v) for k,v in stats.items()}, flush=True)
    del masks
    if not hits:
        return

    # Transpose the full downward-edge lists once. Intersecting up[v]
    # with I_w below therefore tests every reflection rise, not just covers.
    low = np.concatenate([d.ravel() for d in down[1:]])
    offsets = np.r_[0,np.cumsum(np.bincount(low,minlength=N),dtype=np.int64)]
    high = np.repeat(np.arange(N,dtype=np.int32), L.astype(np.int32))
    up = high[np.argsort(low,kind="stable")]
    del low, high
    tmp = np.full(N,-1,dtype=np.int32)
    present = np.full(N,-1,dtype=np.int32)

    @lru_cache(maxsize=192)
    def ideal(w):
        if not w:
            return np.array([0],dtype=np.int32)
        base = ideal(int(par[w]))
        tmp[base] = w
        images = R[base,letter[w]]
        return np.concatenate((base, images[tmp[images] != w]))

    samples = {}
    for w in sorted(hits):
        I = ideal(w)
        present[I] = w
        deg = {}
        def ups(v):
            a = up[offsets[v]:offsets[v+1]]
            return a[present[a] == w]
        def degree(v):
            if v not in deg:
                deg[v] = int(L[v])+len(ups(v))
                assert deg[v] >= L[w]
            return deg[v]

        for tag in {recipes[i][0] for i in hits[w]}:
            stats[tag]["distinct_truncated_tops"] += 1
        for i in hits[w]:
            tag,params,arms,bans,edges = recipes[i]
            st = stats[tag]
            assert all(present[v] == w for v in arms)
            assert all(v < 0 or present[v] != w for v in bans)
            for y,z in edges:
                if present[y] != w or present[z] != w or L[z] <= L[y]:
                    continue
                assert y in down[int(L[z])][z-cut[int(L[z])]]
                st["upward_yz"] += 1
                dy,dz = degree(y),degree(z)
                if dy != L[w]:
                    continue
                st["zero_y"] += 1
                if dz == L[w]:
                    continue
                st["zero_y_positive_z"] += 1
                samples.setdefault((tag,"increase"), (params,name(w),name(y),name(z),dy,dz))
                for X in down[int(L[y])][y-cut[int(L[y])]]:
                    x = int(X)
                    if L[x]+1 != L[y]:
                        continue
                    st["lower_cover_incidences"] += 1
                    if degree(x) != L[w]:
                        st["positive_x"] += 1
                        continue
                    neighbors = [int(u) for u in ups(x)]
                    detectors = [u for u in neighbors if degree(u) > L[w]]
                    if detectors:
                        rise = min(int(L[u])-int(L[x]) for u in detectors)
                        st["zero_x_min_detector_rise_"+str(rise)] += 1
                        continue
                    # Independently re-count every ambient degree by adding
                    # one at each endpoint of every edge with upper end in I.
                    all_deg = np.zeros(N,dtype=np.int32)
                    all_deg[I] = L[I]
                    for h in range(1,21):
                        vertices = I[L[I] == h]
                        ds = down[h][vertices-cut[h]].ravel()
                        assert np.all(present[ds] == w)
                        np.add.at(all_deg,ds,1)
                    assert all_deg[z] > L[w] and all_deg[y] == all_deg[x] == L[w]
                    assert len(neighbors) == int(L[w])-int(L[x])
                    assert all(all_deg[u] == L[w] for u in neighbors)
                    print("COUNTEREXAMPLE", case, "J=empty", tag, params,
                          "w,x,y,z", tuple(map(name,(w,x,y,z))),
                          "lengths", [int(L[v]) for v in (w,x,y,z)],
                          "interval_size",len(I),
                          "degrees_x_y_z",[int(all_deg[v]) for v in (x,y,z)],
                          "all_upward_neighbors_of_x",
                          [(name(u),int(L[u]),int(all_deg[u])) for u in neighbors],
                          flush=True)
                    return True
    print("AMBIENT", case, {k:dict(v) for k,v in stats.items()},
          "increase_examples_(parameters,w,y,z,dy,dz)", samples, flush=True)
    ideal.cache_clear()

if not search("443"):
    search("366")
```

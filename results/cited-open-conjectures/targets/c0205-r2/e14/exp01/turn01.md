```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import json
import tempfile
import zipfile
import numpy as np

K = range(6)
masks = np.arange(64, dtype=np.int16)
bits = ((masks[:, None] >> np.arange(6)) & 1).astype(np.int16)
pc = bits.sum(axis=1).astype(np.int16)
perms = list(permutations(K))

def forests(f):
    seen = set()
    reps = []
    for edges in combinations(combinations(K, 2), f):
        components = [{i} for i in K]
        for i, j in edges:
            a = next(s for s in components if i in s)
            b = next(s for s in components if j in s)
            if a is b:
                break
            components.remove(b)
            a.update(b)
        else:
            for signs in product(range(2), repeat=f):
                arcs = tuple((v, u) if b else (u, v)
                             for (u, v), b in zip(edges, signs))
                word = sum(1 << (6*i+j) for i, j in arcs)
                if word in seen:
                    continue
                orbit = {sum(1 << (6*p[i]+p[j]) for i, j in arcs)
                         for p in perms}
                seen.update(orbit)
                reps.append((tuple((i, i) for i in K) + arcs, len(orbit)))
    assert len(seen) == {4: 17280, 5: 41472}[f]
    return reps

def partitions(f):
    def grow(s):
        if len(s) == f:
            yield s
        else:
            for a in range(max(s)+2):
                yield from grow(s+(a,))
    return list(grow((0,)))

def ftypes(f):
    ans = set()
    parts = partitions(f)
    for r in parts:
        for c in parts:
            es = tuple(zip(r, c))
            if len(set(es)) != f:
                continue
            if not any(len({i for i,j in t}) == len({j for i,j in t}) == 3
                       for t in combinations(es, 3)):
                continue
            forms = []
            for p in permutations(range(max(c)+1)):
                rows = [0]*6
                for i,j in es:
                    rows[i] |= 1 << p[j]
                forms.append(tuple(sorted(rows)))
            ans.add(min(forms))
    return sorted(ans)

def rows(es):
    z = [0]*6
    for i, j in es:
        z[i] |= 1 << j
    return tuple(z)

def transpose(z):
    return tuple(sum(((v >> j) & 1) << i for i,v in enumerate(z)) for j in K)

@lru_cache(None)
def neighborhoods(z):
    n = [0]*64
    for s in range(1,64):
        t = s & -s
        n[s] = n[s^t] | z[t.bit_length()-1]
    return np.array(n, dtype=np.int16)

@lru_cache(None)
def outside_limit(z):
    # If all rows of s miss b opposite-block columns, then each nonempty
    # a contained in s needs |a|+3 neighbors among N_z(a) and 6-b columns.
    lim = (3 + pc[neighborhoods(z)] - pc).copy()
    lim[0] = 6
    for j in K:
        sel = masks[(masks & (1 << j)) != 0]
        lim[sel] = np.minimum(lim[sel], lim[sel ^ (1 << j)])
    return lim

@lru_cache(None)
def margin_ok(r, c):
    # Exact capacitated Hall test for a 6x6 binary matrix of margins r,c
    # with a prescribed zero rectangle [U,J]. Test every source row subset.
    if min(r+c) < 0 or max(r+c) > 6 or sum(r) != sum(c):
        return np.zeros((64,64), dtype=bool)
    sums = bits @ np.array(r)
    cap = np.array([bits @ np.minimum(c, t) for t in range(7)])
    good = np.ones((64,64), dtype=bool)
    for a in range(1,64):
        t = pc[a]
        good &= (cap[t,63] - cap[t,:] + cap[t-pc[masks & a],:] >= sums[a])
    return good

def block_ok(fside, hside):
    r = tuple(4-v.bit_count() for v in fside)
    c = tuple(5-v.bit_count() for v in hside)
    return (margin_ok(r,c)
            & (pc[None,:] <= outside_limit(fside)[:,None])
            & (pc[:,None] <= outside_limit(hside)[None,:]))

def skeleton_rects(es):
    # Left shore = X rows U and Y rows I; right = X columns J and Y columns W.
    hits = np.zeros((64,64), dtype=np.int16)
    eid = hits.copy()
    for e,(i,j) in enumerate(es):
        a = bits[:,i,None] * bits[None,:,j]
        hits += a
        eid += e*a
    I,J = np.nonzero(hits == 1)
    U,W = np.indices((64,64)).reshape(2,-1)
    chunks = []
    for t in range(2,11):
        ab = np.flatnonzero(pc[I]+pc[J] == t)
        cd = np.flatnonzero(pc[U]+pc[W] == 10-t)
        if not len(ab) or not len(cd):
            continue
        ii,jj = np.repeat(I[ab], len(cd)),np.repeat(J[ab], len(cd))
        uu,ww = np.tile(U[cd], len(ab)),np.tile(W[cd], len(ab))
        ok = (pc[ii]+pc[uu] >= 2) & (pc[ii]+pc[uu] <= 8)
        chunks.append(np.array([eid[ii,jj],ii,jj,uu,ww], dtype=np.uint8)[:,ok])
    return np.concatenate(chunks,axis=1)

def disjoint_choices(options):
    opts = sorted((tuple(sorted(set(a),key=int.bit_count)) for a in options),
                  key=len)
    @lru_cache(None)
    def visit(i, used):
        return i == len(opts) or any(
            visit(i+1,used|a) for a in opts[i] if not used & a)
    return visit(0,0)

def incident_ok(es, E,I,J,U,W):
    for side, shores in [(1, (I.astype(np.int16)<<6)|U),
                         (0, (W.astype(np.int16)<<6)|J)]:
        for v in K:
            group = [e for e,a in enumerate(es) if a[side] == v]
            if len(group) > 1 and not disjoint_choices(
                    [np.unique(shores[E==e]).tolist() for e in group]):
                return False
    return True

# Independent relabelings are used in the diagonal-augmented matrix:
# H fixes Y rows and X columns; F fixes X rows and Y columns. Every actual
# loopless completion occurs here, with an internal diagonal matching in
# each block. This first pass only imposes necessary conditions.
tmp = tempfile.NamedTemporaryFile(prefix="matched12-", suffix=".zip", delete=False)
tmp.close()
meta = []
with zipfile.ZipFile(tmp.name, "w", compression=zipfile.ZIP_DEFLATED,
                     compresslevel=1) as archive:
    for f in (4,5):
        hs, fs = forests(f), ftypes(f)
        count = Counter()
        largest = 0
        for hi,(es,orbit) in enumerate(hs):
            h = rows(es)
            ht = transpose(h)
            if max(v.bit_count() for v in h+ht) > 4:
                count["H_degree_impossible"] += 1
                continue
            E,I,J,U,W = skeleton_rects(es)
            for fi,F in enumerate(fs):
                count["HF_tested"] += 1
                P = block_ok(F,ht)
                T = block_ok(transpose(F),h)
                keep = P[U,J] & T[W,I] & ((neighborhoods(F)[U] & W) == 0)
                e,i,j,u,w = (a[keep] for a in (E,I,J,U,W))
                if len(np.unique(e)) != len(es):
                    count["missing_individual_witness"] += 1
                    continue
                if not incident_ok(es,e,i,j,u,w):
                    count["incident_disjointness_failure"] += 1
                    continue
                count["survive"] += 1
                largest = max(largest,len(e))
                name = f"{f}-{hi}-{fi}"
                data = np.column_stack((e,i,j,u,w)).astype(np.uint8)
                archive.writestr(name, data.tobytes())
                meta.append((name,es,F,orbit))
        print("f =",f,"H orbits =",len(hs),"labeled =",sum(s for _,s in hs),
              "F types =",len(fs),"results =",dict(count),
              "max witness records in a surviving pair =",largest,flush=True)
    archive.writestr("meta.json",json.dumps(meta))
print("Shared-completion input:",tmp.name,"instances:",len(meta))
```

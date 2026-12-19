```python
from pathlib import Path
from functools import cache
from collections import Counter
import hashlib
import numpy as np

out = Path("/tmp/kalai-three-stars-yrkwm16t")
s1 = np.load(out / "stage1.npz")
s2 = np.load(out / "stage2-deficit.npz")
A, B, ca = s1["A"], s1["B"], s1["C_of_A"].copy()
x, y, m = s2["B_rows"], s2["bin_rows"], s2["match"]
rng = np.random.default_rng(67003)

chords = [(i,j) for i in range(15) for j in range(i+2,15) if (i,j)!=(0,14)]
bit = {e: 1 << k for k,e in enumerate(chords)}
@cache
def triang(i,j):
    if j-i <= 2:
        return (0,)
    ans = []
    for k in range(i+1,j):
        sides = bit.get((i,k),0) | bit.get((k,j),0)
        right = triang(k,j)
        for t in triang(i,k):
            u = t | sides
            ans.extend(u | v for v in right)
    return tuple(ans)
T = triang(0,14)
triang.cache_clear()
assert len(T) == 742900 and all(t.bit_count()==12 for t in T)
mask64 = (1<<64)-1
lo = np.fromiter((t & mask64 for t in T), np.uint64, count=len(T))
hi = np.fromiter((t >> 64 for t in T), np.uint64, count=len(T))

C = np.sort(ca)
fixedB = np.isin(ca,B)
movableC = (A != ca) & ~fixedB
ba = np.full(len(A), -1, np.int32)
ba[fixedB] = ca[fixedB]
ok = m >= 0
ba[y[m[ok]]] = x[ok]
free = list(map(int,x[~ok]))
hall = np.zeros(len(T), bool)
hall[s2["Z"]] = True
old_neighbors = np.zeros(len(A),bool)
old_neighbors[s2["N_bin_rows"]] = True
assert len(free) == (ba<0).sum() == 556
assert not np.any(old_neighbors[ba<0])

al, ah, cl, ch = lo[A], hi[A], lo[ca], hi[ca]
bl, bh = lo[np.maximum(ba,0)], hi[np.maximum(ba,0)]
ul, uh = al|cl, ah|ch

def putB(h,i):
    ba[h] = i
    bl[h], bh[h] = lo[i], hi[i]

def swapC(h,k):
    ca[[h,k]] = ca[[k,h]]
    for j in (h,k):
        cl[j], ch[j] = lo[ca[j]], hi[ca[j]]
        ul[j], uh[j] = al[j]|cl[j], ah[j]|ch[j]

def sample(arr, cap):
    if len(arr) <= cap:
        return rng.permutation(arr)
    return rng.choice(arr, size=cap, replace=False)

def verify_partial():
    assert np.array_equal(np.sort(ca), C)
    assigned = ba[ba>=0]
    assert np.array_equal(np.sort(np.r_[assigned, np.array(free,np.int32)]), B)
    assert np.all((A==ca) | (((al&cl)|(ah&ch))==0))
    j = np.flatnonzero(ba>=0)
    assert np.all(((al[j]&bl[j])|(ah[j]&bh[j]))==0)
    assert np.all((ca[j]==ba[j]) | (((cl[j]&bl[j])|(ch[j]&bh[j]))==0))
    assert np.array_equal(ba[fixedB], ca[fixedB])
    assert np.all(A[~movableC & ~fixedB]==ca[~movableC & ~fixedB])

def repair(h, donor_cap, free_cap, stats):
    # h is a missing B slot outside the original Hall neighborhood unless
    # already repaired. A C swap is a length-four alternating cycle in stage 1.
    donors = []
    if movableC[h]:
        valid = (movableC & (ba>=0) &
                 (((al & cl[h]) | (ah & ch[h]) |
                   (bl & cl[h]) | (bh & ch[h]) |
                   (cl & al[h]) | (ch & ah[h])) == 0))
        donors = sample(np.flatnonzero(valid),donor_cap).tolist()
        if not donors:
            stats["no C donor"] += 1

    order = rng.permutation(len(free))
    for k in [-1] + donors:
        cnew = int(ca[h if k==-1 else k])
        target = T[A[h]] | T[cnew]
        for fi in order:
            bnew = free[fi]
            if not (T[bnew] & target):
                if k >= 0:
                    swapC(h,k)
                putB(h,bnew)
                free.pop(int(fi))
                stats["direct, C swap" if k>=0 else "direct, no swap"] += 1
                return True

        # Instead of requiring the unmatched B itself to fit h, move an
        # assigned B from j to h and place the unmatched one at j.
        tl, th = np.uint64(target & mask64), np.uint64(target >> 64)
        available = (~fixedB & (ba>=0) & (((bl & tl) | (bh & th))==0))
        if k >= 0:
            available[k] = False
        js = np.flatnonzero(available)
        if not len(js):
            continue
        jl, jh = ul[js], uh[js]
        for fi in order[:free_cap]:
            bnew = free[fi]
            idx = np.flatnonzero(((jl & lo[bnew]) | (jh & hi[bnew]))==0)
            if not len(idx):
                continue
            j = int(js[rng.choice(idx)])
            displaced = int(ba[j])
            if k >= 0:
                swapC(h,k)
            putB(j,bnew)
            putB(h,displaced)
            free.pop(int(fi))
            stats["via B move, C swap" if k>=0 else "via B move, no swap"] += 1
            return True
    stats["not repaired"] += 1
    return False

verify_partial()
print("initial Hall complement slots", (~old_neighbors[y]).sum(),
      "of which empty", len(free), "singleton holes", ((ba<0)&(A==ca)).sum(),
      flush=True)
for p,(dc,fc) in enumerate([(6,8),(24,24),(80,64)]):
    if not free:
        break
    stats = Counter()
    for tick,h in enumerate(rng.permutation(np.flatnonzero(ba<0)),1):
        repair(int(h),dc,fc,stats)
        if tick % 100 == 0:
            print("pass",p+1,"holes tried",tick,"remaining",len(free),flush=True)
    verify_partial()
    np.savez_compressed(out/"repair-state.npz", A=A, B=B, C_of_A=ca, B_of_A=ba,
                        free=np.array(free,np.int32))
    print("pass",p+1,dict(stats),"remaining",len(free),flush=True)

if not free:
    table = np.column_stack((A,ba,ca)).astype("<i4")
    union = np.unique(table)
    hist = Counter()
    for i,j,k in table:
        d = len({i,j,k})
        assert (T[i]|T[j]|T[k]).bit_count()==12*d
        hist[d] += 1
    for col,e in enumerate([(1,14),(0,2),(5,7)]):
        exact = np.fromiter((i for i,t in enumerate(T) if t & bit[e]),np.int32)
        assert np.array_equal(np.sort(table[:,col]),exact)
    assert len(union) == sum(d*v for d,v in hist.items())
    np.savez_compressed(out/"partition.npz", bins_ABC=table, chords=np.array(chords))
    print("VERIFIED PARTITION",len(table),"histogram",dict(hist),
          "distinct",len(union),"table sha256",hashlib.sha256(table.tobytes()).hexdigest())
else:
    holes = np.flatnonzero(ba<0)
    print("residual hole indices",holes[:30].tolist(),
          "residual free B IDs",free[:30],"state",out/"repair-state.npz")
```

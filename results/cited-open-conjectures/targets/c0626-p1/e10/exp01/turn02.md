```python
import itertools as it
import json
from collections import Counter
from pathlib import Path
import numpy as np

catalog = json.loads(Path("/tmp/egz-eight-pair-xbqz9f_x/cores.json").read_text())
occ = np.array(list(it.product(range(3), repeat=8)), dtype=np.int16)
sizes = occ.sum(axis=1)
def vectors(d):
    return np.arange(3**d)[:, None] // (3**np.arange(d)) % 3
def holes(C):
    d = C["d"]
    q = 3**d
    u = vectors(d)[C["U"]]
    s = (occ @ u % 3) @ (3**np.arange(d))
    counts = np.bincount(sizes*q+s, minlength=17*q).reshape(17,q)
    return (counts == 0).sum(axis=1)
def compositions(n, k):
    for cuts in it.combinations(range(n+k-1), k-1):
        a = (-1,) + cuts + (n+k-1,)
        yield tuple(b-c-1 for c,b in zip(a,a[1:]))

# W has zero total in the quotient by the linear span of the normalized
# core. Its zero-sum atoms there have size <= 2*(7-d)+1. Every union of
# atoms can be tested against a full layer of the core.
def parts(n, hi):
    if n == 0:
        yield ()
    for k in range(1, min(n, hi)+1):
        for rest in parts(n-k,k):
            yield (k,) + rest
keep = []
for i,C in enumerate(catalog):
    possible = []
    for p in parts(14, 2*(7-C["d"])+1):
        mask = 1
        for k in p:
            mask |= mask << k
        if not any(mask >> (15-k) & 1 for k in C["full"] if 0 <= 15-k <= 14):
            possible.append(p)
    if possible:
        keep.append(i)
    if C["d"] <= 4 and possible:
        print("low-dimensional exceptional core", i, "full",C["full"],
              "atom partitions",possible)
print("after quotient atom test",sorted(Counter(catalog[i]["d"] for i in keep).items()))

# For any exceptional 4-flat core with full layer 12, the quotient
# support must be a cap with multiplicity <=2. Enumerate marked affine
# bases of that support. Translation is then uniquely determined by
# sum(W)=0 since 14 is invertible mod 3.
for i in list(keep):
    C = catalog[i]
    if C["d"] != 4 or 12 not in C["full"]:
        continue
    checked = Counter()
    viable = Counter()
    for f in range(4):
        V = vectors(f)
        pw = 3**np.arange(f)
        q = len(V)
        third = ((-V[:,None,:]-V[None,:,:])%3) @ pw
        B = (0,) + tuple(map(int,pw))
        def grow(S, xs):
            if len(S) >= 7:
                doubles = 14-len(S)
                if 0 <= doubles <= len(S):
                    for I in it.combinations(S,doubles):
                        vals = S + I
                        shift = V[list(vals)].sum(axis=0) % 3
                        v = (V[list(vals)]+shift)%3
                        assert not np.any(v.sum(axis=0)%3)
                        checked[f] += 1
                        # All full-layer lengths are odd singleton counts
                        # in the exceptional case. Only the smaller half
                        # is needed by complementarity of both W and core.
                        dp = np.zeros((8,)+(3,)*f, dtype=bool)
                        dp[(0,)+(0,)*f] = True
                        ax = tuple(range(1,f+1))
                        bad = False
                        for z in v:
                            dp[1:] |= np.roll(dp[:-1], tuple(z), axis=ax)
                            if any(dp[(j,)+(0,)*f] for j in range(8)
                                   if 15-j in C["full"]):
                                bad=True
                                break
                        if not bad:
                            viable[f] += 1
            if len(S) >= 14:
                return
            for j,x in enumerate(xs):
                forbidden = {int(third[x,y]) for y in S}
                grow(S+(x,),tuple(y for y in xs[j+1:] if y not in forbidden))
        banned = set(B) | {int(third[a,b]) for a,b in it.combinations(B,2)}
        grow(B,tuple(x for x in range(q) if x not in banned))
    print("exceptional core",i,"marked quotient profiles",dict(checked),
          "passing full layers",dict(viable),flush=True)
    if not viable:
        keep.remove(i)

# Generate quotient multiplicities up to GL(7-d,3), retaining sum zero.
# For each zero-quotient subprofile, fix all but one fiber and vary the
# chosen points there: at least max(m-k+1,k+1) distinct lifted sums for
# 0<k<m. All must fit in holes of the required core layer.
out = []
for d in (5,6,7):
    f = 7-d
    V = vectors(f)
    q = len(V)
    pw = 3**np.arange(f)
    perms = []
    for entries in it.product(range(3), repeat=f*f):
        A = np.array(entries,dtype=int).reshape(f,f)
        p = ((V @ A)%3) @ pw
        if len(set(p.tolist())) == q:
            perms.append(p)
    coreids = [i for i in keep if catalog[i]["d"] == d]
    H = np.array([holes(catalog[i]) for i in coreids])
    seen = set()
    nprof = 0
    survivors = Counter()
    for m in compositions(14,q):
        if m in seen or np.any((np.array(m) @ V)%3):
            continue
        ma = np.array(m)
        seen.update(tuple(ma[p]) for p in perms)
        nprof += 1
        req = np.zeros(17,dtype=int)
        active = np.flatnonzero(ma)
        va = V[active]
        mt = ma[active]
        sub = np.array(list(it.product(*(range(v+1) for v in mt))), dtype=np.int16)
        sz = sub.sum(axis=1)
        ix = (sz <= 7) & np.all((sub @ va)%3 == 0,axis=1)
        z = sub[ix]
        lower = np.where((z>0)&(z<mt),np.maximum(mt-z+1,z+1),1).max(axis=1)
        np.maximum.at(req,15-sz[ix],lower)
        for j in np.flatnonzero(np.all(H >= req,axis=1)):
            i=coreids[j]
            out.append((i,m))
            survivors[i]+=1
    print("d",d,"zero-total quotient profiles up to GL",nprof,
          "core-profile trials",len(coreids)*nprof,"survivors",sum(survivors.values()),
          "per-core histogram",dict(Counter(survivors[i] for i in coreids)),flush=True)
path = Path("/tmp/egz-eight-pair-xbqz9f_x/profiles.json")
path.write_text(json.dumps(out))
print("saved",len(out),"surviving normalized profiles")
```

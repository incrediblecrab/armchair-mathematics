```python
from math import comb
from itertools import combinations
from collections import Counter
from hashlib import sha256
from struct import pack
from time import monotonic
import numpy as np

start = monotonic()
s = 15
full = (1 << s) - 1
pc = int.bit_count

def peak(x, y, length):
    h = best = 0
    for j in range(length):
        h += ((x >> j) & 1) + ((y >> j) & 1) - 1
        best = max(best, h)
    return best

def K(m):
    r = m - (m % 2)
    return (1 << (m-r)) * sum(comb(r, j) for j in range(r//2+1, r+1))

splits = {m: K(m)*K(19-m) for m in range(2, 18)}
P = max(splits.values())
assert P == 71796
print("product", P, "maximizing split lengths", [m for m in splits if splits[m] == P], flush=True)

ids, zz, rr, uu, vv, ww, aa, alt = ([] for _ in range(8))
for z in range(1 << s):
    d = peak(z, z, s)
    r = int(f"{full ^ z:015b}"[::-1], 2)
    for u in range(3):
        for v in range(3):
            if d < 2*u or d+s-2*pc(z) < 2*v:
                continue
            ids.append(9*z+3*u+v)
            zz.append(z); rr.append(r); uu.append(u); vv.append(v)
            ww.append(comb(2,u)*comb(2,v))
            aa.append(2-u+pc(z & 63) >= 5 and pc(z >> 7)+v <= 4)
            alt.append(2-u+pc(z & 255) >= 6 and pc(z >> 9)+v <= 3)

N = len(ids)
A = [i for i in range(N) if aa[i]]
O = [i for i in range(N) if not aa[i]]
assert sum(ww[i] for i in A) == sum(w for w,b in zip(ww,alt) if b) == P
print("surviving profiles/masks", N, sum(ww), "anchors/outsiders", len(A), len(O),
      "alternative product exchange weight", sum(ww[i] for i in O if alt[i]), flush=True)

# For each five-bit chunk, test whether EVERY cut in it misses the quota.
# The same table on reversed complemented middle bits tests common omissions.
Z, R, U, V, W = map(np.asarray, (zz,rr,uu,vv,ww))
lut = np.array([[peak(k,l,5) for l in range(32)] for k in range(32)], dtype=np.int16)
pop = np.array([pc(i) for i in range(1 << s)], dtype=np.int16)
def bits(b):
    return int.from_bytes(np.packbits(b, bitorder="little").tobytes(), "little")

def signature(z, u):
    return tuple(((z >> j) & 31)*(j+3) + j-pc(z & ((1<<j)-1))+u for j in (0,5,10))
sig = [signature(z,u)+signature(r,v) for z,u,r,v in zip(zz,uu,rr,vv)]

def bad_rows(order):
    ix = np.asarray(order)
    tables = []
    for z,deficit in ((Z[ix],U[ix]),(R[ix],V[ix])):
        for j in (0,5,10):
            base = pop[z & ((1<<j)-1)] - deficit
            k_other = (z >> j) & 31
            table = []
            for k in range(32):
                score = base + lut[k,k_other]
                table.extend(bits(score < threshold) for threshold in range(j+3))
            tables.append(table)
    a,b,c,d,e,f = tables
    def row(i):
        h,k,l,m,n,o = sig[i]
        return (a[h] & b[k] & c[l]) | (d[m] & e[n] & f[o])
    return row

def direct_bad(i,j):
    d = peak(zz[i],zz[j],s)
    return d < uu[i]+uu[j] or d+s-pc(zz[i])-pc(zz[j]) < vv[i]+vv[j]

def degrees(order, query):
    row = bad_rows(order)
    w = W[np.asarray(order)]
    two, four = bits(w == 2), bits(w == 4)
    cnt = [0]*N
    mass = [0]*N
    for i in query:
        b = row(i)
        c = b.bit_count()
        cnt[i] = c
        mass[i] = c + (b & two).bit_count() + 3*(b & four).bit_count()
    for k in range(140):
        i = query[(k*7919) % len(query)]
        j = (k*3571) % len(order)
        assert bool((row(i) >> j) & 1) == direct_bad(i,order[j])
    return cnt,mass

oc,om = degrees(O,range(N))
ac,am = degrees(A,O)
print("cross-conflicts", sum(oc[i] for i in A), "degree tables ready", flush=True)
assert sum(oc[i] for i in A) == sum(ac[i] for i in O)

def attempt(mode):
    akey,okey,alt_first = mode
    def ka(i):
        return ((oc[i],) if akey == "count" else (om[i],oc[i])) + (ids[i],)
    def ko(i):
        score = {"totalmass": (am[i]+om[i],),
                 "crossmass": (am[i],ac[i]),
                 "totalcount": (ac[i]+oc[i],),
                 "crosscount": (ac[i],)}[okey]
        return ((not alt[i],) if alt_first else ()) + score + (ids[i],)
    anchors = sorted(A,key=ka)
    order = sorted(O,key=ko)
    row = bad_rows(order)
    live = (1 << len(order))-1
    rem = ww.copy()
    groups = []
    for i in anchors:
        neighborhood = row(i)
        while rem[i]:
            cand = live & neighborhood
            grp = [i]
            positions = []
            while cand:
                bit = cand & -cand
                j = bit.bit_length()-1
                m = order[j]
                positions.append(j)
                grp.append(m)
                cand &= row(m)  # row(m) omits its own bit by self-compatibility
            cost = min(rem[m] for m in grp)
            for m in grp:
                rem[m] -= cost
            for j,m in zip(positions,grp[1:]):
                if not rem[m]:
                    live ^= 1 << j
            groups.append((cost,grp))
    left = sum(rem)
    print("order", mode, "residual weight", left, "residual profiles", live.bit_count(),
          "certified upper bound pending recheck", P+left, flush=True)
    return left,groups,rem

modes = [
    ("count","totalmass",False), ("mass","crossmass",False),
    ("count","crossmass",True), ("mass","totalmass",True),
    ("count","totalcount",False), ("count","crosscount",True),
]
best = None
for mode in modes:
    if best is not None and monotonic()-start > 225:
        break
    left,groups,rem = attempt(mode)
    if best is None or left < best[0]:
        best = left,groups,rem,mode
    if left == 0:
        break

left,groups,rem,mode = best
use = [0]*N
hist = Counter()
digest = sha256()
pairs = cost_sum = 0
for cost,grp in groups:
    assert cost > 0 and aa[grp[0]] and all(not aa[i] for i in grp[1:])
    for i,j in combinations(grp,2):
        assert direct_bad(i,j)
        pairs += 1
    for i in grp:
        use[i] += cost
    hist[len(grp)] += 1
    cost_sum += cost
    record = [cost,len(grp),*(ids[i] for i in grp)]
    digest.update(pack("<"+"I"*len(record), *record))
assert cost_sum == P and all(k+r == w for k,r,w in zip(use,rem,ww))
assert all(rem[i] == 0 for i in A)
print("RECHECKED", mode, "groups", len(groups), "size histogram", sorted(hist.items()),
      "pairs", pairs, "anchor cost", cost_sum, "uncovered", left,
      "upper bound", P+left, "sha256", digest.hexdigest())
if left:
    print("first residual (ID,weight) pairs", [(ids[i],rem[i]) for i in O if rem[i]][:30])
```

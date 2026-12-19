```python
import itertools as it
import math
import time
import base64
import zlib
from collections import Counter
from functools import lru_cache
import numpy as np

start_time = time.monotonic()
perms = [tuple((a*j+b) % 5 for j in range(5))
         for a in range(1, 5) for b in range(5)]
T = math.comb(21, 10)

# Rebuild the profiles in this run; no dependence on temporary files.
def profiles():
    rows = [[] for _ in range(22)]
    for h in it.product(range(11), repeat=5):
        if sum(h) <= 21:
            rows[sum(h)].append(h)
    H = [np.array(x, dtype=np.int16) for x in rows]
    weights = np.array([14641, 1331, 121, 11, 1])
    keys = [x[:, np.array(perms)] @ weights for x in H]
    F = []
    for m, level in enumerate(rows):
        f = np.zeros((len(level), 11, 5), dtype=np.int32)
        if not m:
            f[0, 0, 0] = 1
        else:
            ids = {x:i for i,x in enumerate(rows[m-1])}
            src, dst = [[] for _ in range(5)], [[] for _ in range(5)]
            for i,h in enumerate(level):
                j = next(j for j,v in enumerate(h) if v)
                q = list(h)
                q[j] -= 1
                src[j].append(ids[tuple(q)])
                dst[j].append(i)
            for j in range(5):
                if dst[j]:
                    prev = F[-1][src[j]]
                    f[dst[j]] = prev
                    f[dst[j], 1:] += np.roll(prev[:, :-1], j, axis=2)
        F.append(f)
    out, scores = [], []
    for e in range(11, 22):
        o = 21-e
        p2 = sum(math.comb(o,k)*math.comb(e,10-k) for k in range(0,11,2))
        for i in np.flatnonzero(keys[e][:,0] == keys[e].max(axis=1)):
            stab = np.flatnonzero(keys[e][i] == keys[e][i,0])
            ix = np.flatnonzero(keys[o][:,0] == keys[o][:,stab].max(axis=1))
            out.append(np.column_stack((np.broadcast_to(H[e][i],(len(ix),5)),H[o][ix])))
            b = (F[o][ix]*F[e][i,::-1][:,[0,4,3,2,1]]).sum(axis=2)
            scores.append(18*b[:,::2].sum(axis=1)-3*p2-6*b.sum(axis=1)+T)
    return np.concatenate(out), np.concatenate(scores).astype(np.int32)

h, score = profiles()
idx = np.flatnonzero(score <= 0)
assert (len(h), len(idx), int(score.min())) == (335269, 9535, -702780)

def flow_sieve():
    order = np.argsort(score,kind="stable")
    H, S = h[order], score[order]
    allbits = (1 << len(S))-1
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    def tables(a):
        pref = np.cumsum(np.sort(a,axis=1)[:,::-1],axis=1)
        return [[bits(pref[:,k] <= v) for v in range(22)]
                for k in range(a.shape[1]-1)]
    one = tables(H)
    two = [tables(H[:,:5]),tables(H[:,5:])]
    parity = H[:,:5].sum(axis=1)
    masses = {e:bits(parity==e) for e in range(11,22)}
    tot = H[:,:5]+H[:,5:]
    mx = np.maximum(H[:,:5],H[:,5:])
    five = [{(v,c):bits((tot[:,j]==v) & (mx[:,j]<=c))
             for v in range(21) for c in range((v+1)//2,min(v,10)+1)}
            for j in range(5)]
    def least(b, offset):
        v = b >> offset
        return int(S[offset+(v & -v).bit_length()-1]) if v else 10**8
    bounds, weak = [], []
    for i in idx:
        r = h[i].tolist()
        b1 = allbits
        for k,tab in enumerate(one,1):
            b1 &= tab[sum(min(v,k) for v in r)]
        b2 = masses[sum(r[:5])]
        for z in range(2):
            for k,tab in enumerate(two[z],1):
                b2 &= tab[sum(min(v,2*k) for v in r[5*z:5*z+5])]
        q = [(r[j]+r[j+5],min(r[j],5)+min(r[j+5],5)) for j in range(5)]
        b5 = 0
        for p in perms:
            b = five[0][q[p[0]]]
            for j in range(1,5):
                if not b:
                    break
                b &= five[j][q[p[j]]]
            b5 |= b
        offset = int(np.searchsorted(S,score[i]))
        bounds.append(int(score[i])+10*least(b1,offset)+5*least(b2,offset)+2*least(b5,offset))
        weak.append(int(score[i])+10*least(b1,0)+5*least(b2,0)+2*least(b5,0))
    bounds, weak = np.array(bounds),np.array(weak)
    assert np.all(bounds >= weak)
    print("flow: excluded unrestricted / lowest direction; zero bounds; min/max bound:",
          int((weak>0).sum()),int((bounds>0).sum()),int((bounds==0).sum()),
          int(bounds.min()),int(bounds.max()))
    return idx[bounds<=0]

keep = flow_sieve()
def bymax(indices):
    return sorted(Counter(h[indices].max(axis=1).tolist()).items()) if len(indices) else []
print("after flow:",len(keep),bymax(keep),"seconds:",round(time.monotonic()-start_time,1),flush=True)

# Horizontal restricted sumsets are ten-bit masks. Fullness of their
# Minkowski sum is invariant under independent translations of the masks.
rot = [[((v<<j)|(v>>(10-j))) & 1023 for v in range(1024)] for j in range(10)]
norm = [min(rot[j][v] for j in range(10)) for v in range(1024)]
reps = sorted(set(norm[1:]),key=lambda v:(v.bit_count(),v))
rank = {v:i for i,v in enumerate(reps)}
sub = {v:sum(1<<rank[u] for u in reps
             if any((rot[j][u] & v)==rot[j][u] for j in range(10)))
       for v in reps}
def minimal(values):
    kept, seen = [], 0
    for v in sorted(set(values),key=rank.__getitem__):
        if not seen & sub[v]:
            kept.append(v)
            seen |= 1<<rank[v]
    return tuple(kept)

def masksum(a,b):
    v = 0
    for j in range(10):
        if a >> j & 1:
            v |= rot[j][b]
    return norm[v]
add = {(a,b):masksum(a,b) for a in reps for b in reps}
unit, full = (1,), (1023,)
@lru_cache(None)
def product(A,B):
    if A==full or B==full:
        return full
    if A==unit:
        return B
    if B==unit:
        return A
    return minimal(add[a,b] for a in A for b in B)

families = [[set() for k in range(c+1)] for c in range(11)]
for mask in range(1024):
    c = mask.bit_count()
    residues = [0]*(c+1)
    t = mask
    while True:
        j = sum(x for x in range(10) if t>>x & 1) % 10
        residues[t.bit_count()] |= 1<<j
        if not t:
            break
        t = (t-1)&mask
    for k,v in enumerate(residues):
        families[c][k].add(norm[v])
F = [[minimal(s) for s in row] for row in families]
assert F[10][0]==F[10][10]==unit and all(x==full for x in F[10][1:-1])

def forced(profile):
    # All rows can simultaneously be all-even if their sizes are at most five.
    if max(profile)<=5:
        return False
    rows = sorted(((int(c),(5*(i//5)+6*(i%5))%10)
                   for i,c in enumerate(profile) if c),reverse=True)
    m = len(rows)
    suf = [[0]*11 for _ in range(m+1)]
    suf[m][0] = 1
    choices = []
    for c,y in rows:
        choices.append(sorted(range(c+1),key=lambda k:(abs(c-2*k),k)))
    for i in reversed(range(m)):
        c,y = rows[i]
        for t in range(11):
            v = 0
            for k in range(min(c,t)+1):
                v |= rot[k*y%10][suf[i+1][t-k]]
            suf[i][t] = v
    @lru_cache(None)
    def visit(i,t,r,A):
        if not (suf[i][t] >> r & 1):
            return False
        if A==full:
            return True
        if i==m or not t:
            return False
        c,y = rows[i]
        for k in choices[i]:
            if k<=t:
                rr = (r-k*y)%10
                if suf[i+1][t-k] >> rr & 1 and visit(i+1,t-k,rr,product(A,F[c][k])):
                    return True
        return False
    result = visit(0,10,0,unit)
    visit.cache_clear()
    return result

surv = np.array([i for i in keep if not forced(h[i])],dtype=int)
print("occupancy: excluded / survived:",len(keep)-len(surv),len(surv))
print("survivors by maximum row:",bymax(surv))
print("survivor mask over original 9535 nonpositive indices, little-bit packed, zlib+base85:",
      base64.b85encode(zlib.compress(np.packbits(np.isin(idx,surv),bitorder="little").tobytes(),9)).decode())
for i in surv[:25]:
    print("survivor",int(i),"CRT profile",h[i].tolist(),"score",int(score[i]))
print("seconds:",round(time.monotonic()-start_time,1))
```

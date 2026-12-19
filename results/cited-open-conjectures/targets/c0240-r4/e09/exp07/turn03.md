```python
from collections import Counter
import numpy as np

N, F = 8192, 8191
J = np.arange(N)
def rot(x, k):
    return ((x << k) | (x >> (13-k))) & F
def orbitmin(x):
    return min(rot(x,k) for k in range(13))
pc = np.array([x.bit_count() for x in range(N)], dtype=np.uint8)
power = np.array([1 << k for k in range(27)], dtype=np.int32)
lines = [rot(523,i) for i in range(13)]
has = np.array([any(x & l == l for l in lines) for x in range(N)])
block = ~has[::-1]
six = J[(pc == 6) & block & ~has]
mins = np.array(lines + list(map(int,six)))
assert len(mins) == 247 and all(any(x&m == m for m in mins) for x in J[block])
def unions(xs):
    a = np.asarray(xs,dtype=np.uint32)
    u = np.zeros((len(a),N),dtype=np.uint16)
    for i in range(13):
        b = 1<<i
        u[:,b:2*b] = u[:,:b] | (((a<<i | a>>(13-i))&F)[:,None])
    return u

# Normalize C by translating B, and normalize E separately by relabeling
# i -> i+k (which translates all its marked translates by 2k).
cs = [1] + [1 | 1<<d for d in range(1,7)]
es = [x for x in range(1,N) if pc[x]<=3 and x==orbitmin(x)]
aa = J[(pc>=3) & (pc<=12)]
rep = np.array([orbitmin(int(x)) for x in aa])
ar = np.unique(rep)
cu = dict(zip(cs,unions(cs)))
cu1 = dict(zip(cs,unions([rot(c,1) for c in cs])))
upper0 = np.zeros((7,N),dtype=np.int32)
eligible0 = np.zeros_like(upper0)
for start in range(0,len(ar),32):
    a = ar[start:start+32]
    u = unions(a)
    for h,c in enumerate(cs):
        w = power[26-pc[u]-pc[cu[c]]]
        for i in range(13):
            q = w.reshape(len(a),-1,2,1<<i)
            q[:,:,0] -= q[:,:,1]
        assert w.min()>=0 and np.all(w.sum(1)==1<<26)
        upper0[h,a] = w[:,has].sum(1) + np.maximum(w[:,six],w[:,F^six]).sum(1)
        eligible0[h,a] = w[:,block].sum(1)

# Bound 1: the subfamily with no flipped witness maps into mutually
# intersecting eligible old profiles, hence weighs <= upper0. Every other
# eligible member needs both a flipped and an unflipped witness (|E|<4).
# Bound 2: if its old profile is not a blocker, any new minimal blocker
# must use a flip. Bound 3: union bound over all new minimal blockers.
stats = {}
for h,c in enumerate(cs):
    for e in es:
        key = (int(pc[c]),int(pc[e]))
        if key not in stats:
            stats[key] = [Counter(),Counter(),None]
        cnt, hist, _ = stats[key]
        old, flip = J[:13][((e >> J[:13])&1)==0], J[:13][((e >> J[:13])&1)==1]
        dif = Counter((int(j)-int(i))%13 for i in flip for j in old)
        m0,m1 = mins & (F^e),mins&e
        mixed = (m1!=0)
        assert np.all(m0!=0)
        for start in range(0,len(aa),256):
            a = aa[start:start+256]
            r = rep[start:start+256]
            target = power[26-pc[a]-pc[c]]
            pair = np.zeros(len(a),dtype=np.int64)
            for d,mult in dif.items():
                # Translate the flipped index to 0; odd seed of B+1 is A,
                # even seed C+1. The unflipped seeds are A+d and C+d.
                size = pc[rot(a,d) | rot(c,1)] + pc[a | rot(c,d)]
                pair += mult*power[26-size]
            ub = upper0[h,r].astype(np.int64) + pair
            cnt['cases'] += len(a)
            keep = np.flatnonzero(2*ub>=target)
            cnt['pair prune below half'] += len(a)-len(keep)
            if not len(keep):
                continue
            ak = a[keep]
            # Evaluate only the required index unions, rather than all 8192.
            def sparse_unions(indices):
                unique, inv = np.unique(indices,return_inverse=True)
                table = np.zeros((len(ak),len(unique)),dtype=np.uint16)
                for i in range(13):
                    col = np.flatnonzero((unique>>i)&1)
                    if len(col):
                        table[:,col] |= rot(ak,i)[:,None].astype(np.uint16)
                return table[:,inv]
            ev = sparse_unions(m0) | cu1[c][m1]
            od = sparse_unions(m1) | cu[c][m0]
            z = power[26-pc[ev]-pc[od]]
            bound = np.minimum(ub[keep], np.minimum(z.sum(1),
                        eligible0[h,r[keep]] + z[:,mixed].sum(1)))
            t = target[keep]
            cnt['remaining >= half'] += int(np.count_nonzero(2*bound>=t))
            cnt['remaining >= 3506/4096'] += int(np.count_nonzero(4096*bound>=3506*t.astype(np.int64)))
            cnt['remaining >= target'] += int(np.count_nonzero(bound>=t))
            for k in np.unique(pc[ak]):
                use = np.flatnonzero((pc[ak]==k) & (2*bound>=t))
                if len(use):
                    hist[int(k)] += len(use)
            i = int(np.argmax(bound/t))
            cur = stats[key][2]
            if cur is None or int(bound[i])*cur[1] > cur[0]*int(t[i]):
                stats[key][2] = (int(bound[i]),int(t[i]),int(ak[i]),c,e)
    print("finished C mask",c,flush=True)
for k,(cnt,hist,top) in sorted(stats.items()):
    print("(|C|,flips)",k,dict(cnt),"remaining >=half by |A|",dict(sorted(hist.items())),
          "max upper among pair survivors (upper,target,A,C,E)",top,flush=True)
```

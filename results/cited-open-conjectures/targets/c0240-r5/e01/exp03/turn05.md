```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = monotonic()
pc = np.array([s.bit_count() for s in range(128)], dtype=np.uint8)
power = np.array([1 << j for j in range(29)], dtype=np.int32)
F = np.array([[sum(1 << ((a*j+d)%7) for j in range(7) if s >> j & 1)
               for s in range(128)] for a in range(1,7) for d in range(7)], dtype=np.int32)
pairs = np.arange(16384)
P = 128*F[:,pairs//128]+F[:,pairs%128]
best = P.min(axis=0)
which = P.argmin(axis=0)
prefixes = np.flatnonzero(pairs == best)

def batches4():
    # Canonical row tuple under cyclic row rotation and a common affine column map.
    for p in prefixes:
        x,y = divmod(int(p),128)
        suffix = P[P[:,p] == p].min(axis=0)
        s = np.flatnonzero(suffix == pairs)
        for k in (1,2,3):
            z,t = s//128,s%128
            a,b = ((128*y+z,128*t+x), (s,p), (128*t+x,128*y+z))[k-1]
            s = s[(best[a] > p) | ((best[a] == p) & (suffix[P[which[a],b]] >= s))]
        z,t = s//128,s%128
        size = pc[x]+pc[y]+pc[z]+pc[t]
        ok = (size >= 4) & (size < 28)
        if ok.any():
            yield x,y,z[ok],t[ok]

def burnside(m):
    n = 7*m
    total = 0
    for d in range(m):
        for a in range(1,7):
            for e in range(7):
                perm = [7*((x+d)%m)+(a*j+e)%7 for x in range(m) for j in range(7)]
                seen = set()
                poly = [1]+[0]*n
                for i in range(n):
                    if i in seen:
                        continue
                    v,k = i,0
                    while v not in seen:
                        seen.add(v); k += 1; v = perm[v]
                    for j in range(n,k-1,-1):
                        poly[j] += poly[j-k]
                total += sum(poly[4:n])
    assert total % (42*m) == 0
    return total//(42*m)

U = np.zeros((128,128), dtype=np.uint8)
s7 = np.arange(128)
for j in range(7):
    h = 1 << j
    U[:,h:2*h] = U[:,:h] | (((s7 << j) | (s7 >> (7-j))) & 127)[:,None]

@lru_cache(maxsize=768)
def local(x,y):
    return 7-pc[U[x,None,:] | U[y,:,None]]

def weights(rows):
    e = sum(local(x,rows[k-1]) for k,x in enumerate(rows))
    w = power[e].ravel()
    for k in range(14):
        h = 1 << k
        v = w.reshape(-1,2*h)
        v[:,:h] -= v[:,h:]
    n = 7*len(rows)
    assert w.min() >= 0 and w.sum() == 1 << n
    assert w[1::2].sum() == 1 << (n-sum(x.bit_count() for x in rows))
    return w

# Rigorous shortcut: the union bound gives a lower bound for the pivot-only
# signature and an upper bound for the left mass via the 35 satellite triples.
triples = [sum(1 << (7+j) for j in t) for t in combinations(range(7),3)]
J = np.array([1]+[1 | (1 << j) for j in range(1,14)]+triples+[s|1 for s in triples])
E = 7-pc[U[pairs[:,None]//128,J&127] | U[pairs[:,None]%128,J>>7]]

def easy4(x,y,z,t):
    h = power[E[128*x+t]+E[128*y+x]+E[128*z+y]+E[128*t+z]]
    lower = np.maximum(0,h[:,0]-h[:,1:14].sum(1))
    upper = (h[:,14:49]-h[:,49:84]).sum(1)
    return upper <= lower

cyclic = [sum(1 << ((j+d)%7) for d in (0,1,3)) for j in range(7)]
designs = sorted({tuple(sorted(sum(1 << p[j] for j in range(7) if s >> j & 1)
                               for s in cyclic)) for p in permutations(range(7))})
rules = [('five',A,np.array([(s&A).bit_count() >= 3 for s in range(128)]))
         for z in combinations(range(7),5) for A in [sum(1 << i for i in z)]]
rules += [('Fano',D,np.array([any(s&l == l for l in D) for s in range(128)])) for D in designs]
assert len(rules) == 51

rank = np.array(sorted(range(8192),key=lambda s:(-s.bit_count(),s)))
def packed(a):
    return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
allow = [packed((rank & (1 << j)) == 0) for j in range(13)]
nb = [(1 << 8192)-1]
for i in range(1,8192):
    b = i & -i
    nb.append(nb[i^b] & allow[b.bit_length()-1])
all3 = rank[np.array([int(s).bit_count() >= 3 for s in rank])]
row3 = rank[pc[rank>>6] >= 3]

class Cut:
    def __init__(self,w,n):
        self.raw = w[::2]
        self.rc = w[1::2][rank]
        self.live = packed(self.rc != 0)
        self.r0 = int(w[1])
        self.inf = (1 << n)+1

    def opt(self,L):
        mass = int(self.raw[L].sum())
        if mass <= self.r0:
            return 0,(), 'pivot-only'
        live,rem = self.live,self.rc.tolist()
        for i in L:
            need = int(self.raw[i])
            js = nb[i] & live
            while js:
                bit = js & -js
                k = bit.bit_length()-1
                amt = min(rem[k],need)
                rem[k] -= amt; need -= amt
                if rem[k] == 0:
                    live ^= bit
                if not need:
                    break
                js ^= bit
            if need:
                break
        else:
            return 0,(), 'greedy'
        rs = np.flatnonzero(self.rc)
        ids = np.empty(8192,dtype=np.int32)
        ids[rs] = np.arange(len(rs))+len(L)
        source = len(L)+len(rs)
        sink = source+1
        u = [source]*len(L)+list(ids[rs])
        v = list(range(len(L)))+[sink]*len(rs)
        cap = list(self.raw[L])+list(self.rc[rs])
        for a,i in enumerate(L):
            js = nb[i] & self.live
            while js:
                bit = js & -js
                u.append(a); v.append(ids[bit.bit_length()-1]); cap.append(self.inf)
                js ^= bit
        g = coo_matrix((np.array(cap,dtype=np.int32),(u,v)),shape=(sink+1,sink+1)).tocsr()
        f = maximum_flow(g,source,sink)
        gain = mass-int(f.flow_value)
        assert 0 <= gain <= mass
        if not gain:
            return 0,(), 'mincut'
        residual = g-f.flow
        residual.eliminate_zeros()
        side = set(breadth_first_order(residual,source,return_predecessors=False))
        return gain,tuple(int(i) for a,i in enumerate(L) if a in side),'mincut'

def direct(rows):
    m,n = len(rows),7*len(rows)
    B = tuple(t for t in range(n) if rows[t%m] >> (t%7) & 1)
    W = tuple(next(t for t in range(n) if t%m == a and t%7 == j)
              for a in range(2) for j in range(7))
    copies = [{(v+t)%n for v in B} for t in W]
    hist = np.zeros(16384,dtype=np.int64)
    hist[-1] = 1
    for v in range(n):
        live = sum(1 << i for i,c in enumerate(copies) if v not in c)
        new = hist.copy()
        np.add.at(new,pairs&live,hist)
        hist = new
    return B,W,hist

def positive(rows,w,X,gain,rule):
    B,W,hist = direct(rows)
    assert np.array_equal(w,hist)
    minimal = []
    for i in sorted(X,key=int.bit_count):
        if not any(j&i == j for j in minimal):
            minimal.append(i)
    ok = np.array([all((s>>1)&i for i in minimal) if s&1 else
                   any((s>>1)&i == i for i in minimal) for s in range(16384)])
    assert all(i&j for i in minimal for j in minimal)
    size,star = int(w[ok].sum()),int(w[1::2].sum())
    assert size == star+gain
    print("POSITIVE",rule,"n",7*len(rows),"B",B,"W",W,
          "minimal nonpivot masks in full 14-bit numbering",[2*i for i in minimal],
          "keep nonpivot supersets and pivot signatures meeting every mask",
          "size",size,"star",star,"gain",gain,flush=True)

def four():
    stats = Counter()
    expected = burnside(4)
    print("m=4 Burnside count",expected,flush=True)
    for x,y,z,t in batches4():
        if monotonic()-start > 247:
            break
        easy = easy4(x,y,z,t)
        stats['triple/pivot certificate'] += int(easy.sum())
        for h in np.flatnonzero(~easy):
            rows = (x,y,int(z[h]),int(t[h]))
            w = weights(rows)
            raw = w[::2]
            if raw.reshape(128,64)[pc>=3].sum() <= w[1]:
                stats['exact pivot-only'] += 1
                continue
            C = Cut(w,28)
            L = row3[raw[row3] != 0]
            g,_,method = C.opt(L)
            stats['row envelope '+method] += 1
            if g:
                if not stats['positive envelopes']:
                    B,W,hist = direct(rows)
                    assert np.array_equal(hist,w)
                    print("m=4 first nonintersecting envelope with positive gain",g,
                          "cyclic B",B,flush=True)
                stats['positive envelopes'] += 1
                for name,A,ok in rules:
                    g,X,method = C.opt(L[ok[L >> 6]])
                    stats[name+' '+method] += 1
                    if g:
                        positive(rows,w,X,g,(name,A,'opposite row'))
                        return True
        stats['completed'] += len(z)
    if monotonic()-start <= 247:
        assert stats['completed'] == expected
    print("m=4 opposite-row: completed reps",stats['completed'],"of",expected,
          "rule cases",51*stats['completed'],"maximum gain 0",
          "counts",dict(stats),"seconds",int(monotonic()-start),flush=True)
    return False

def mixed2():
    # All placements, not just satellites in the opposite row. Each 5-set lies
    # in a 7-set, so checking 21 majority and 30 Fano rules per 7-set suffices.
    choices = list(combinations(range(13),7))
    projection = np.zeros((len(choices),8192),dtype=np.uint8)
    ss = np.arange(8192,dtype=np.uint16)
    for i,z in enumerate(choices):
        for j,k in enumerate(z):
            projection[i] |= (((ss>>k)&1)<<j).astype(np.uint8)
    stats = Counter()
    total = burnside(2)
    for p in prefixes:
        x,y = divmod(int(p),128)
        if best[128*y+x] < p or not 4 <= x.bit_count()+y.bit_count() < 14:
            continue
        if monotonic()-start > 278:
            break
        rows = (x,y)
        w = weights(rows)
        C = Cut(w,14)
        L = all3[C.raw[all3] != 0]
        g,_,_ = C.opt(L)
        if g == 0:
            stats['universal envelope saturated'] += 1
        else:
            @lru_cache(maxsize=4096)
            def opt(key):
                mask = np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                                     count=len(L),bitorder='little').astype(bool)
                return C.opt(L[mask])[:2]
            for i,z in enumerate(choices):
                if i%64 == 0 and monotonic()-start > 278:
                    print("m=2 mixed partial orbit rows",rows,"completed 7-sets",i,flush=True)
                    break
                s = projection[i,L]
                if not opt(np.packbits(pc[s] >= 3,bitorder='little').tobytes())[0]:
                    continue
                stats['seven-set envelope positive'] += 1
                for name,A,ok in rules:
                    g,X = opt(np.packbits(ok[s],bitorder='little').tobytes())
                    if g:
                        positive(rows,w,X,g,(name,A,'satellite indices after pivot',z))
                        return
            else:
                stats['completed'] += 1
                continue
            break
        stats['completed'] += 1
    if monotonic()-start <= 278:
        assert stats['completed'] == total
    per = comb(13,5)+30*comb(13,7)
    print("m=2 arbitrary placements: completed reps",stats['completed'],"of",total,
          "distinct-rule cases in completed reps",per*stats['completed'],
          "maximum gain 0","counts",dict(stats),flush=True)

if not four():
    mixed2()
```

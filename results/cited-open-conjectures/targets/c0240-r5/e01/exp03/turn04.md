```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

m, n = 3, 21
W = tuple(next(t for t in range(n) if (t % m, t % 7) == (a,j))
          for a in range(2) for j in range(7))
def cycpts(b):
    return tuple(t for t in range(n) if b >> (7*(t%m)+t%7) & 1)

def rot7(b,t):
    return ((b << t) | (b >> (7-t))) & 127

# Quotient only by translating B and multiplying the column coordinate by a unit.
# These operations preserve W with pivot (0,0), up to relabeling satellite columns.
maps = [[sum(1 << ((a*j+d)%7) for j in range(7) if b >> j & 1)
         for b in range(128)] for a in range(1,7) for d in range(7)]
def representatives():
    seen = bytearray(1 << n)
    out = []
    for b in range(1,1 << n):
        if seen[b] or not 4 <= b.bit_count() < n:
            continue
        out.append(b)
        x,y,z = b&127,(b>>7)&127,b>>14
        for f in maps:
            u,v,t = f[x],f[y],f[z]
            seen[u+(v<<7)+(t<<14)] = 1
            seen[v+(t<<7)+(u<<14)] = 1
            seen[t+(u<<7)+(v<<14)] = 1
    return out

lines = tuple(sum(1 << ((i+j)%7) for j in (0,1,3)) for i in range(7))
designs = sorted({tuple(sorted(sum(1 << p[j] for j in range(7) if l >> j & 1)
                               for l in lines)) for p in permutations(range(7))})
rules = [('five',A,[(s&A).bit_count() >= 3 for s in range(128)])
         for z in combinations(range(7),5) for A in [sum(1 << j for j in z)]]
rules += [('Fano',A,[any(s&l == l for l in A) for s in range(128)]) for A in designs]
rules = [(name,A,np.array(ok)) for name,A,ok in rules]
assert len(rules) == 51

pc = np.array([s.bit_count() for s in range(128)],dtype=np.uint8)
pow2 = np.array([1 << i for i in range(n+1)],dtype=np.int64)
union = np.zeros((128,128),dtype=np.uint8)
for b in range(128):
    for j in range(7):
        h = 1 << j
        union[b,h:2*h] = union[b,:h] | rot7(b,j)
@lru_cache(maxsize=384)
def missing(a,b):
    # Union contributed to this row by lower shifts of a and upper shifts of b.
    return 7 - pc[union[a,None,:] | union[b,:,None]]
def weights(b):
    x,y,z = b&127,(b>>7)&127,b>>14
    w = pow2[missing(x,z)+missing(y,x)+missing(z,y)].ravel()
    for j in range(14):
        h = 1 << j
        v = w.reshape(-1,2*h)
        v[:,:h] -= v[:,h:]
    assert w.min() >= 0 and w.sum() == 1 << n
    assert w[1::2].sum() == 1 << (n-b.bit_count())
    return w

rank = np.array(sorted(range(8192),key=lambda r:(-r.bit_count(),r)))
def packed(a):
    return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
allr = (1 << len(rank))-1
allowed = [packed((rank & (1 << j)) == 0) for j in range(13)]
nb = [allr]
for i in range(1,8192):
    bit = i & -i
    nb.append(nb[i^bit] & allowed[bit.bit_length()-1])
env = pc >= 3
all3 = np.array([i.bit_count() >= 3 for i in range(8192)])
roworder = rank[env[rank >> 6]]
stats = Counter()

class Cuts:
    def __init__(self,w):
        self.raw = w[::2]
        self.rc = w[1::2][rank]
        self.live = packed(self.rc != 0)
        self.L = roworder[self.raw[roworder] != 0]
        self.ro = int(w[1])

    def optimize(self,L,label,extract=False):
        mass = int(self.raw[L].sum())
        if mass <= self.ro:
            stats[label+' pivot-only'] += 1
            return 0, ()
        live, rem = self.live, self.rc.tolist()
        for i in L:
            need = int(self.raw[i])
            js = nb[i] & live
            while js:
                bit = js & -js
                k = bit.bit_length()-1
                amt = min(rem[k],need)
                rem[k] -= amt
                need -= amt
                if rem[k] == 0:
                    live ^= bit
                if not need:
                    break
                js ^= bit
            if need:
                break
        else:
            stats[label+' greedy'] += 1
            return 0, ()
        stats[label+' mincut'] += 1
        rs = np.flatnonzero(self.rc)
        ids = np.empty(8192,dtype=np.int32)
        ids[rs] = np.arange(len(rs))+len(L)
        source = len(L)+len(rs)
        sink = source+1
        u = [source]*len(L) + list(ids[rs])
        v = list(range(len(L))) + [sink]*len(rs)
        cap = list(self.raw[L])+list(self.rc[rs])
        for a,i in enumerate(L):
            js = nb[i] & self.live
            while js:
                bit = js & -js
                u.append(a); v.append(ids[bit.bit_length()-1]); cap.append((1 << n)+1)
                js ^= bit
        g = coo_matrix((np.array(cap,dtype=np.int32),(u,v)),shape=(sink+1,sink+1)).tocsr()
        f = maximum_flow(g,source,sink)
        gain = mass-int(f.flow_value)
        assert 0 <= gain <= mass
        if not (gain and extract):
            return gain, ()
        res = g-f.flow
        res.eliminate_zeros()
        side = set(breadth_first_order(res,source,return_predecessors=False))
        return gain, tuple(int(i) for a,i in enumerate(L) if a in side)

    def evaluate(self,X):
        js = 0
        for i in X:
            js |= nb[i]
        drop = np.unpackbits(np.frombuffer(js.to_bytes(1024,'little'),dtype=np.uint8),
                             bitorder='little').astype(bool)
        return int(sum(int(self.raw[i]) for i in X)),int(self.rc[drop].sum()),rank[~drop & (self.rc>0)]

def positive(b,w,C,X,gain,name,A):
    adds,dels,keep = C.evaluate(X)
    accepted = sorted([2*i for i in X]+[2*int(j)+1 for j in keep])
    assert adds-dels == gain and all(i & j for i in accepted for j in accepted)
    S = np.arange(1 << n,dtype=np.int32)
    sig = np.zeros(len(S),dtype=np.uint16)
    for h,t in enumerate(W):
        c = sum(1 << ((i+t)%n) for i in cycpts(b))
        sig[(S&c)==c] |= 1 << h
    assert np.array_equal(np.bincount(sig,minlength=16384),w)
    size = int(w[accepted].sum())
    assert size == (1 << (n-b.bit_count()))+gain
    print("POSITIVE",name,A,"n",n,"cyclic B",cycpts(b),"cyclic W",W,
          "adds/deletes",adds,dels,"size/star",size,size-gain,
          "nonpivot masks (full 14-bit)",[2*i for i in X],
          "keep every pivot mask intersecting each listed mask",flush=True)

def main():
    start = monotonic()
    demo = 127 | (1 << 7)
    w = weights(demo)
    C = Cuts(w)
    ok = np.array([any(s&l==l for l in lines) for s in range(128)])
    L = C.L[ok[C.L >> 6]]
    g,_ = C.optimize(L,'demo')
    print("m=3 Fano example: cyclic B",cycpts(demo),"W",W,"line masks",lines,
          "take-all adds/deletes",C.evaluate(L)[:2],"star",w[1::2].sum(),
          "optimized gain",g,flush=True)
    stats.clear()
    reps = representatives()
    print("m=3 orbit count",len(reps),flush=True)
    for b in reps:
        if monotonic()-start > 247:
            break
        w = weights(b)
        raw = w[::2]
        R0 = int(w[1])
        if int(raw[all3].sum()) <= R0:
            stats['all 13 envelope pivot-only'] += 1
        elif int(raw.reshape(128,64)[env].sum()) <= R0:
            stats['row envelope pivot-only'] += 1
        else:
            C = Cuts(w)
            g,_ = C.optimize(C.L,'row envelope')
            if g:
                stats['positive nonintersecting envelope'] += 1
                for name,A,ok in rules:
                    L = C.L[ok[C.L >> 6]]
                    g,X = C.optimize(L,name,True)
                    if g:
                        positive(b,w,C,X,g,name,A)
                        return
        stats['B complete'] += 1
        if stats['B complete'] % 5000 == 0:
            print("processed",stats['B complete'],"elapsed seconds",int(monotonic()-start),
                  flush=True)
    print("m=3 W={0,1} x Z7: completed B reps",stats['B complete'],"of",len(reps),
          "certified rule cases",51*stats['B complete'],"max gain",0,
          "certificate counts",dict(stats),flush=True)

main()
```

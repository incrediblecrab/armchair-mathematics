```python
from itertools import combinations, permutations
from collections import Counter
from math import gcd
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# The whole group for m=2. W is in row-major CRT order; B is in cyclic coordinates.
n = 14
W = tuple(next(t for t in range(n) if t % 2 == a and t % 7 == j)
          for a in range(2) for j in range(7))
bc = np.array([s.bit_count() for s in range(1 << n)], dtype=np.int16)
def rot(b,t):
    return ((b << t) | (b >> (n-t))) & ((1 << n)-1)
def pts(b):
    return tuple(i for i in range(n) if b >> i & 1)
def representatives():
    seen = set()
    for b in range(1,1 << n):
        if b in seen or not 4 <= b.bit_count() < n:
            continue
        for a in range(1,n):
            if gcd(a,n) == 1:
                c = sum(1 << (a*i % n) for i in pts(b))
                seen.update(rot(c,t) for t in range(n))
        yield b

lines = tuple(sum(1 << ((i+j)%7) for j in (0,1,3)) for i in range(7))
designs = sorted({tuple(sorted(sum(1 << p[j] for j in range(7) if L >> j & 1)
                               for L in lines)) for p in permutations(range(7))})
rules = [('five', A, tuple((s&A).bit_count() >= 3 for s in range(128)))
         for z in combinations(range(7),5) for A in [sum(1 << j for j in z)]]
rules += [('Fano', A, tuple(any((s&l) == l for l in A) for s in range(128)))
          for A in designs]
assert len(rules) == 51

def weights(b):
    u = np.zeros(1 << n, dtype=np.int32)
    for i,t in enumerate(W):
        h = 1 << i
        u[h:2*h] = u[:h] | rot(b,t)
    w = np.left_shift(np.int64(1), (n-bc[u]).astype(np.int64))
    for i in range(n):
        h = 1 << i
        a = w.reshape(-1,2*h)
        a[:,:h] -= a[:,h:]
    assert w.min() >= 0 and w.sum() == 1 << n
    assert w[1::2].sum() == 1 << (n-b.bit_count())
    return w

class Cuts:
    def __init__(self,w):
        self.w = w
        self.R = sorted((int(j) for j in np.flatnonzero(w[1::2])),
                        key=lambda r:(-r.bit_count(),r))
        self.rw = [int(w[2*j+1]) for j in self.R]
        self.L = sorted((int(i) for i in np.flatnonzero(w[::2]) if int(i).bit_count()>=3),
                        key=lambda i:(-i.bit_count(),i))
        # Integer bitsets index the positive-weight right vertices.
        everything = (1 << len(self.R))-1
        forbid = [sum(1 << k for k,r in enumerate(self.R) if r >> j & 1)
                  for j in range(13)]
        self.nb = {}
        for i in self.L:
            bits = i
            allowed = everything
            while bits and allowed:
                bit = bits & -bits
                allowed &= ~forbid[bit.bit_length()-1]
                bits ^= bit
            self.nb[i] = allowed
        self.pivot_only = int(w[1])

    def optimize(self,L):
        w = self.w
        mass = sum(int(w[2*i]) for i in L)
        if mass <= self.pivot_only:
            return 0, (), 'pivot-only'
        rem = self.rw.copy()
        live = (1 << len(rem))-1
        for i in L:
            need = int(w[2*i])
            js = self.nb[i] & live
            while js and need:
                bit = js & -js
                k = bit.bit_length()-1
                amt = min(need,rem[k])
                rem[k] -= amt
                need -= amt
                if rem[k] == 0:
                    live ^= bit
                js ^= bit
            if need:
                break
        else:
            return 0, (), 'greedy flow'
        nr = len(self.R)
        off = len(L)
        source, sink = off+nr, off+nr+1
        u, v, cap = [], [], []
        def edge(a,b,c):
            u.append(a); v.append(b); cap.append(c)
        for a,i in enumerate(L):
            edge(source,a,int(w[2*i]))
            js = self.nb[i]
            while js:
                bit = js & -js
                edge(a,off+bit.bit_length()-1,(1 << n)+1)
                js ^= bit
        for k,rw in enumerate(self.rw):
            edge(off+k,sink,rw)
        g = coo_matrix((np.array(cap,dtype=np.int32),(u,v)),
                       shape=(sink+1,sink+1)).tocsr()
        f = maximum_flow(g,source,sink)
        gain = mass-int(f.flow_value)
        assert gain >= 0
        if not gain:
            return 0, (), 'mincut'
        residual = g-f.flow
        residual.eliminate_zeros()
        assert residual.data.min() > 0
        side = set(breadth_first_order(residual,source,return_predecessors=False))
        return gain, tuple(i for a,i in enumerate(L) if a in side), 'mincut'

    def delta(self,X):
        js = 0
        for i in X:
            js |= self.nb[i]
        D = [r for k,r in enumerate(self.R) if js >> k & 1]
        return sum(int(self.w[2*i]) for i in X), sum(int(self.w[2*r+1]) for r in D), D

def verify(b,C,X,gain,rule):
    adds,dels,D = C.delta(X)
    kept = {2*i for i in X} | {2*j+1 for j in set(C.R)-set(D)}
    assert all(i & j for i in kept for j in kept)
    copies = [rot(b,t) for t in W]
    hist = Counter(sum(1 << i for i,c in enumerate(copies) if (s&c)==c)
                   for s in range(1 << n))
    assert all(hist[k] == C.w[k] for k in range(1 << n))
    size = sum(hist[k] for k in kept)
    assert size == (1 << (n-b.bit_count()))+gain and adds-dels == gain
    print("verified",rule,"B",pts(b),"W",W,"adds/deletes",adds,dels,
          "size/star",size,size-gain,flush=True)
    if gain:
        print("positive accepted masks and counts",[(k,hist[k]) for k in sorted(kept)],
              flush=True)

def main():
    demo = 2 | sum(1 << i for i in range(0,n,2))
    C = Cuts(weights(demo))
    L = tuple(i for i in C.L if any(((i >> 6)&l)==l for l in lines))
    g,X,_ = C.optimize(L)
    print("cyclic Fano lines (opposite-row bit masks)",lines,
          "optimized gain",g,flush=True)
    verify(demo,C,L,C.delta(L)[0]-C.delta(L)[1],'take all cyclic Fano')

    count = Counter()
    nonsingle = Counter()
    for b in representatives():
        count['B reps'] += 1
        C = Cuts(weights(b))
        # This is only an upper-bound envelope: it need not be intersecting.
        # Saturation rules out every choice of five or seven among all 13 satellites.
        g,_,method = C.optimize(C.L)
        count['13-envelope '+method] += 1
        if g == 0:
            count['all 13 satellites universally covered'] += 1
            continue
        Lrow = [i for i in C.L if (i >> 6).bit_count() >= 3]
        g,_,method = C.optimize(Lrow)
        count['opposite-row envelope '+method] += 1
        if g == 0:
            count['opposite-row envelope saturated after 13-envelope failed'] += 1
            continue
        for label,A,ok in rules:
            L = [i for i in Lrow if ok[i >> 6]]
            g,X,method = C.optimize(L)
            nonsingle[(label,method)] += 1
            if g:
                verify(b,C,X,g,(label,A))
                return
    print("m=2 search; exact opposite-row cases",51*count['B reps'],
          "maximum gain",0,"certificates",dict(count),
          "individual certificates",dict(nonsingle),flush=True)

main()
```

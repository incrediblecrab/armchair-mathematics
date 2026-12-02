```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
import time
import numpy as np

start = time.monotonic()
def word(s): return tuple(map(int, s))
def text(w): return ''.join(map(str, w)) or 'e'

class Star:
    def __init__(self, n):
        self.n = n
        self.J = tuple(i for i in range(n) if i != 2)
        self.A = 2*np.eye(n, dtype=np.int32)
        for i in self.J:
            self.A[i,2] = self.A[2,i] = -1

    def c(self, v, i): return (v >> (10*i)) & 1023

    def h(self, v, i):
        return ((1 + sum(self.c(v,j) for j in self.J)) if i == 2
                else self.c(v,2)) - 2*self.c(v,i)

    def s(self, v, i):
        d = self.h(v,i)
        assert np.all((0 <= self.c(v,i)+d) & (self.c(v,i)+d < 1024))
        return v + d*(1 << (10*i))

    def rep(self, v):
        w = []
        while v:
            i = next(i for i in range(self.n) if self.h(v,i) < 0)
            w.append(i)
            v = self.s(v,i)
        return tuple(w)

    def act(self, w):
        v = 0
        for i in reversed(w):
            v = self.s(v,i)
        return v

    def perm(self, v, source_order):
        return ((self.c(v,2) << 20) +
                sum(self.c(v,i) << (10*j) for i,j in zip(source_order, self.J)))

    def canon(self, v):
        return self.perm(v, sorted(self.J, key=lambda i:self.c(v,i)))

    def data(self, v):
        w = self.rep(v)
        L = len(w)
        K = np.array([0], dtype=np.int64)
        for i in reversed(w):
            x = K[self.h(K,i) > 0]
            K = np.union1d(K,self.s(x,i))
        N = len(K)
        G = np.empty((N,self.n), dtype=np.int32)
        f = np.zeros(N, dtype=np.int32)
        for i in reversed(range(self.n)):
            t = self.s(K,i)
            k = np.searchsorted(K,t).clip(max=N-1)
            G[:,i] = np.where(K[k] == t,k,-1)
            f[t < K] = i
        p = G[np.arange(N), f]
        p[0] = 0
        assert p.min() >= 0 and np.all(p[1:] < np.arange(1,N))
        l = (K != 0).astype(np.int32)
        t = p.copy()
        while t.any():
            l += l[t]
            t = t[t]
        levels = [np.flatnonzero(l == k) for k in range(L+1)]
        assert len(levels[-1]) == 1 and K[levels[-1][0]] == v
        R = np.empty((N,self.n), dtype=np.int64)
        R[0] = [1 << i for i in range(self.n)]
        D = np.full((N,L), -1, dtype=np.int32)
        M = np.zeros((N,L), dtype=np.uint8)
        for k,r in enumerate(levels[1:],1):
            t,i = p[r],f[r]
            R[r] = R[t] - R[t,i,None]*self.A[i]
            D[r,0] = t
            if k > 1:
                a = D[t,:k-1]
                j = i[:,None]
                b = G[a,j]
                assert b.min() >= 0
                D[r,1:k] = b
                m = np.where(a == b, R[a,j], 0)
                assert np.all((m >= 0) & ((m & (m-1)) == 0) & (m < 1 << self.n))
                M[r,1:k] = M[t,:k-1] ^ m.astype(np.uint8)
        q = l - L + np.bincount(D[D >= 0],minlength=N)
        assert q.min() == 0 and not q[levels[-1][0]]
        live = q > 0
        for k in range(L,0,-1):
            r = levels[k]
            live[D[r[live[r]],:k]] = True
        eligible = (q == 0) & live
        r,j = np.nonzero((q[:,None] > 0) & (M == 0) & (D >= 0))
        a = D[r,j]
        det = np.bincount(a,minlength=N)
        cov = np.bincount(a[l[r] == l[a]+1],minlength=N)
        return K,l,D,M,q,eligible,det,cov

    def label(self, b, j):
        w = self.rep(b)
        r = [int(i == w[j]) for i in range(self.n)]
        for i in reversed(w[:j]):
            r[i] = (sum(r[j] for j in self.J) if i == 2 else r[2]) - r[i]
        return tuple(r)

    def leq(self,a,b):
        for i in self.rep(b):
            if self.h(a,i) < 0: a = self.s(a,i)
        return a == 0

def certificate(g,v,data,a):
    K,l,D,M,q,elig,det,cov = data
    near = [(int(r),int(j)) for r,j in zip(*np.nonzero((D == a) & (M == 0)))]
    adjacent = {r for r,j in near}
    zs = sorted(np.flatnonzero((q > 0) & (l > l[a])),
                key=lambda z:(z in adjacent,l[z],int(K[z])))
    z = next(z for z in zs if g.leq(int(K[a]),int(K[z])))
    L = len(g.rep(v))+len(g.J)
    return dict(words_before_01345=[text(g.rep(p)) for p in (v,int(K[a]),int(K[z]))],
                lengths_w_x_z=[L,int(l[a])+5,int(l[z])+5],
                degrees_x_z=[L+int(q[a]),L+int(q[z])],
                all_maximal_neighbors=[(g.label(int(K[r]),j),int(l[r])+5,L+int(q[r]))
                                       for r,j in near])

old, new = Star(5), Star(6)
seed = old.act(word('2012342012342012342012'))
K,l,D,M,q,elig,det,cov = old.data(seed)
sources = set()
r,j = np.nonzero((q[:,None] > 0) & (D >= 0) & (M == 0))
for b,pos in zip(r,j):
    a = D[b,pos]
    if elig[a] and det[a] == 1 and all(old.label(int(K[b]),int(pos))):
        sources.add(int(K[a]))
assert len(sources) == 24

@cache
def lifts(p,leaf):
    if not p: return frozenset([0])
    out = set()
    for i in range(5):
        if old.h(p,i) < 0:
            for a in lifts(old.s(p,i),leaf):
                for j in ((i,5) if i == leaf else (i,)):
                    assert new.h(a,j) > 0
                    out.add(new.s(a,j))
    return frozenset(out)

def direct_audit():
    jobs = defaultdict(set)
    orders = list(permutations(new.J))
    for leaf in old.J:
        xs = set().union(*(lifts(a,leaf) for a in sources))
        for v in lifts(seed,leaf):
            if not (new.c(v,5) and new.c(v,leaf)): continue
            key = new.canon(v)
            for o in orders:
                if new.perm(v,o) == key:
                    jobs[key].update(new.perm(x,o) for x in xs)
    counts, H = Counter(), Counter()
    best = None
    for v,direct in sorted(jobs.items()):
        data = new.data(v)
        K,l,D,M,q,eligible,det,cov = data
        for a in np.flatnonzero(np.isin(K,np.array(sorted(direct),dtype=np.int64))):
            if q[a] > 0: counts['positive start'] += 1
            elif not eligible[a]: counts['regular above'] += 1
            else:
                counts['neutral with positive witness'] += 1
                H[int(cov[a]),int(det[a]-cov[a])] += 1
                score = int(det[a]),int(cov[a]),int(np.count_nonzero((D == a) & (M == 0)))
                if best is None or score < best[0]:
                    best = score,certificate(new,v,data,a)
    print('144 OLD PAIRS, ALL REDUCED EXPRESSIONS AND STABILIZERS:',
          len(jobs),'top orbits;',dict(counts),dict(H),'retained',best,flush=True)
direct_audit()
lifts.cache_clear()

# Now remove the sole-detector precondition on the source. Grow a new minimal
# word and its folding in parallel. An old ascent at each step is necessary
# and sufficient to lift an old reduced minimal word. Keep the two leaves
# identified by folding distinguished as an unordered pair until the top.
def grow(front):
    out = {}
    ordinary = (0,1,3)
    for v,p in front.items():
        for i in range(6):
            j = 4 if i == 5 else i
            if old.h(p,j) <= 0: continue
            assert new.h(v,i) > 0
            b,a = new.s(v,i),old.s(p,j)
            o = tuple(sorted(ordinary,key=lambda k:new.c(b,k)))
            pair = tuple(sorted((4,5),key=lambda k:new.c(b,k)))
            b = new.perm(b,o+pair)
            a = old.perm(a,o+(4,))
            assert out.setdefault(b,a) == a
    return out

def exhaustive():
    front = {0:0}
    total,H = Counter(),Counter()
    for depth in range(1,26):
        front = grow(front)
        jobs = sorted({new.canon(v) for v in front if new.c(v,4) and new.c(v,5)})
        stats,hist = Counter(),Counter()
        for v in jobs:
            data = new.data(v)
            K,l,D,M,q,eligible,det,cov = data
            stats['tops'] += 1
            stats['starts'] += len(K)
            stats['neutral'] += int(np.count_nonzero(q == 0))
            stats['eligible'] += int(eligible.sum())
            stats['sole_detector'] += int((eligible & (det == 1)).sum())
            hist.update(zip(map(int,cov[eligible]),map(int,(det-cov)[eligible])))
            for a in np.flatnonzero(eligible & (cov == 0)):
                print('NO DETECTING COVER',certificate(new,v,data,a),flush=True)
                if det[a] == 0:
                    print('COUNTEREXAMPLE',flush=True)
                    return
            if time.monotonic()-start > 247:
                print('PARTIAL depth',depth,'of',len(jobs),'top orbits;',dict(stats),
                      'last top',text(new.rep(v)),flush=True)
                print('ONLY COMPLETED LEVELS',dict(total),dict(sorted(H.items())),flush=True)
                return
        total.update(stats)
        H.update(hist)
        print('ALL proper splits, old length',depth,dict(stats),
              'cumulative seconds',round(time.monotonic()-start,1),flush=True)
    print('ALL COMPLETE',dict(total),dict(sorted(H.items())),flush=True)
exhaustive()
```

```python
from itertools import permutations, product
from collections import Counter, defaultdict
import numpy as np

# Window a means e_i -> sign(a_i) e_|a_i|. A label (i,j,f) swaps
# e_i and f*e_j; (i,i,-1) is a sign flip. Reflection labels act on the left.
class Group:
    def __init__(self, n, typ):
        signs = [s for s in product((1, -1), repeat=n)
                 if typ == "B" or s.count(-1) % 2 == 0]
        self.W = sorted(tuple(a*b for a,b in zip(p,s))
                        for p in permutations(range(1,n+1)) for s in signs)
        self.id = {a:i for i,a in enumerate(self.W)}
        self.e = self.id[tuple(range(1,n+1))]
        A = np.array(self.W, dtype=np.int32)
        powers = (2*n+1)**np.arange(n-1,-1,-1,dtype=np.int32)
        keys = (A+n) @ powers
        assert np.all(keys[1:] > keys[:-1])

        def ids(Y):
            codes = (Y+n) @ powers
            ix = np.searchsorted(keys,codes)
            assert np.array_equal(keys[ix],codes)
            return ix.astype(np.int32)

        self.labels = [(i,j,f) for j in range(2,n+1) for i in range(1,j)
                       for f in (1,-1)]
        if typ == "B":
            self.labels += [(i,i,-1) for i in range(1,n+1)]
        left = []
        for i,j,f in self.labels:
            t = np.arange(n+1,dtype=np.int32)
            t[i],t[j] = f*j,f*i
            left.append(ids(np.sign(A)*t[np.abs(A)]))
        self.N = np.stack(left,axis=1)

        simples = [(i,i+1,1) for i in range(n-1)]
        simples += [(n-1,n-1,-1)] if typ == "B" else [(n-2,n-1,-1)]
        right = []
        for i,j,f in simples:
            Y = A.copy()
            Y[:,i],Y[:,j] = f*A[:,j],f*A[:,i]
            right.append(ids(Y))
        self.R = np.stack(right,axis=1)

        # Count positive roots sent negative. For e_i +/- e_j the sign
        # is the coefficient at the smaller absolute image coordinate.
        L = np.zeros(len(A),dtype=np.int16)
        if typ == "B":
            L += (A<0).sum(axis=1).astype(np.int16)
        for j in range(n):
            for i in range(j):
                L += np.where(abs(A[:,i])<abs(A[:,j]),2*(A[:,i]<0),1).astype(np.int16)
        self.L = L
        assert np.all(abs(L[self.R]-L[:,None])==1)
        assert np.array_equal((L[self.N]<L[:,None]).sum(axis=1),L)
        desc = L[self.R]<L[:,None]
        self.D = (desc @ (1<<np.arange(n))).astype(np.int32)
        self.strip = np.argmax(desc,axis=1)
        h,r = np.nonzero(L[self.N]==L[:,None]-1)
        lo = self.N[h,r]
        self.covers = [(h[L[h]==k],lo[L[h]==k]) for k in range(int(L.max())+1)]

    def word(self,w):
        letters = []
        while w != self.e:
            s = self.strip[w]
            letters.append(int(s))
            w = self.R[w,s]
        return letters[::-1]

    def ideal(self,w):
        I = np.zeros(len(self.W),dtype=bool)
        I[self.e] = True
        for s in self.word(w):
            I |= I[self.R[:,s]]
        assert I[w] and self.L[I].max()==self.L[w]
        return I

    def scan(self,w):
        I = self.ideal(w)
        vertices = np.flatnonzero(I)
        adj = self.N[vertices]
        incident = I[adj]
        d = np.full(len(I),-1,dtype=np.int16)
        d[vertices] = incident.sum(axis=1)
        assert np.array_equal(d[vertices],self.L[vertices] +
            (incident & (self.L[adj]>self.L[vertices,None])).sum(axis=1))
        assert d[w]==self.L[w] and d[vertices].min()>=self.L[w]
        pos = d>self.L[w]
        reached = pos.copy()
        if pos.any():
            for k in range(int(self.L[w]),0,-1):
                hi,lo = self.covers[k]
                reached[lo[reached[hi]]] = True
        assert not np.any(reached & ~I)
        return I,d,pos,reached

    def eligible(self,xs,w):
        adj = self.N[xs]
        K = (self.D[xs] & self.D[w])[:,None]
        return (self.L[adj]>self.L[xs,None]) & ((self.D[adj]&K)==K)

B = Group(5,"B")
records = []
b_comparable = 0
for w in range(len(B.W)):
    I,d,pos,reached = B.scan(w)
    b_comparable += int(I.sum())
    xs = np.flatnonzero((d==B.L[w]) & reached)
    if not len(xs):
        continue
    det = B.eligible(xs,w) & pos[B.N[xs]]
    count = det.sum(axis=1)
    nonflip = det[:,:20].sum(axis=1)
    for x,a,b in zip(xs,nonflip,count):
        records.append((int(a),int(b),-int(B.D[x]&B.D[w]).bit_count(),
                        int(B.L[w]),w,int(x)))

# Deterministic ties: fewest total detectors, largest |K|, shortest top,
# then lexicographic signed windows (top, bottom), using ordinary integers.
records.sort()
bytop = defaultdict(list)
for row in records:
    bytop[row[-2]].append(row)
tops = list(bytop)[:64]
print("B comparable, zero-with-witness, distinct tops:",b_comparable,len(records),len(bytop))
print("B histogram by eligible nonflip count:",sorted(Counter(r[0] for r in records).items()))
print("Selected 64 best-per-top (nonflip,total,|K|) histogram:",
      sorted(Counter((a,b,-k) for w in tops for a,b,k,*_ in [bytop[w][0]]).items()))
assert len(tops)==64

G = Group(6,"D")
emb = np.array([G.id[a+((-6 if sum(v<0 for v in a)%2 else 6),)]
                for a in B.W],dtype=np.int32)
inB = np.zeros(len(G.W),dtype=bool)
inB[emb] = True
assert np.all(inB[G.N[emb,:20]]) and not np.any(inB[G.N[emb,20:]])

totals = Counter()
hist = Counter()
outside_tops = set()
seed_status = Counter()
fliponly_status = Counter()
best = None
for bw in tops:
    w = int(emb[bw])
    I,d,pos,reached = G.scan(w)
    assert np.array_equal(I[emb],B.ideal(bw))
    xs = emb[I[emb]]
    totals["comparable"] += len(xs)
    totals["zero"] += int((d[xs]==G.L[w]).sum())
    adj = G.N[xs]
    eligible = G.eligible(xs,w)
    # Check the involution on every outside pair, even if x has no witness.
    a,b = adj[:,20::2],adj[:,21::2]
    assert np.array_equal(G.L[a],G.L[b]) and np.array_equal(d[a],d[b])
    assert np.array_equal(eligible[:,20::2],eligible[:,21::2])
    det = eligible & pos[adj]
    inside = det[:,:20].sum(axis=1)
    outside = 2*det[:,20::2].sum(axis=1)
    assert np.array_equal(outside,det[:,20:].sum(axis=1))
    qual = (d[xs]==G.L[w]) & reached[xs]
    stats = {}
    for j in np.flatnonzero(qual):
        x = int(xs[j])
        ni,no = int(inside[j]),int(outside[j])
        stats[x] = (ni,no)
        hist[ni,no] += 1
        if not ni:
            outside_tops.add(bw)
        key = (bool(ni+no),bool(ni),ni+no,-int(G.D[x]&G.D[w]).bit_count(),
               int(G.L[w]),w,x)
        if best is None or key<best:
            best = key
    for i,r in enumerate(bytop[bw]):
        if i and r[0]:
            continue
        x = int(emb[r[-1]])
        status = ("positive at bottom" if d[x]>G.L[w] else
                  "no positive witness" if not reached[x] else
                  "inside detector" if stats[x][0] else
                  "outside detector only" if stats[x][1] else "FAILURE")
        if i==0:
            seed_status[status] += 1
        if r[0]==0:
            fliponly_status[status] += 1

print("D comparable embedded pairs, zero bottoms, zero with ambient witness:",
      totals["comparable"],totals["zero"],sum(hist.values()))
print("D (positive eligible inside,outside) histogram:",sorted(hist.items()))
print("D no inside detector: pairs, tops, histogram by outside count:",
      sum(v for (i,o),v in hist.items() if not i),len(outside_tops),
      sorted((o,v) for (i,o),v in hist.items() if not i))
print("D failures:",hist[0,0])
print("D outcomes for the 64 ranking seeds:",dict(seed_status))
print("D outcomes for all B flip-only pairs of selected tops:",dict(fliponly_status))

if best is not None:
    w,x = best[-2:]
    I,d,pos,reached = G.scan(w)
    above = np.zeros(len(I),dtype=bool)
    above[x] = True
    for k in range(int(G.L[x])+1,int(G.L[w])+1):
        hi,lo = G.covers[k]
        above[hi[above[lo] & I[hi]]] = True
    zs = np.flatnonzero(above & pos)
    # Prefer an embedded non-neighbor witness when one exists.
    z = min(map(int,zs),key=lambda y:(not inB[y],y in G.N[x],int(G.L[y]),y))
    assert G.ideal(z)[x] and I[z]
    K = int(G.D[x]&G.D[w])
    print("Closest pair: K (1-based simples)",[s+1 for s in range(6) if K>>s&1])
    for name,v in (("x",x),("w",w),("z",z)):
        print(name,G.W[v],"length",int(G.L[v]),"degree",int(d[v]),
              "reduced word","".join(str(s+1) for s in G.word(v)))
    eligible = G.eligible(np.array([x]),w)[0] & I[G.N[x]]
    print("Complete eligible list (left label, window, length, degree):")
    for j in np.flatnonzero(eligible):
        y = G.N[x,j]
        print(G.labels[j],G.W[y],int(G.L[y]),int(d[y]))
```

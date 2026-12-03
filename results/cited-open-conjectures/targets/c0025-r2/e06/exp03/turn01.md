```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import prod
import numpy as np

def parts(n, m=2):
    if n == 0:
        yield ()
    for i in range(m, n+1):
        for p in parts(n-i, i):
            yield (i,)+p

def kernel(rows, n):
    piv = {}
    for x in rows:
        while x:
            j = x.bit_length()-1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    free = [j for j in range(n) if j not in piv]
    basis = []
    for j in free:
        v = 1 << j
        for i in sorted(piv):
            if (v & piv[i]).bit_count() & 1:
                v |= 1 << i
        basis.append(v)
    return free, basis

def xtab(cols, dtype):
    a = np.zeros(1 << len(cols), dtype=dtype)
    for i, c in enumerate(cols):
        a[1<<i:2<<i] = a[:1<<i] ^ c
    return a

@cache
def invertible(k):
    def ok(x):
        return not kernel([(x >> (i*k)) & ((1<<k)-1) for i in range(k)], k)[0]
    return np.array([ok(x) for x in range(1 << (k*k))])

def GL(n):
    return prod((1<<n)-(1<<j) for j in range(n))

def OC(n, s):
    if n == 0:
        return 1
    a = n//2
    return 2 * 2**(a*(a-1)) * (2**a-s) * prod(4**i-1 for i in range(1,a))

def glcen(p):
    M = Counter(p)
    return 2**(sum(min(i,j) for i in p for j in p)-sum(v*v for v in M.values())) * prod(GL(v) for v in M.values())

def classify(p):
    # W has no singleton chains. Coefficients of Q use upper triangular
    # row order, including the diagonal, starting at the low bit.
    n, k = sum(p), len(p)
    starts = [sum(p[:i]) for i in range(k)]
    heads = [s+m-1 for s,m in zip(starts,p)]
    ij = [(i,j) for i in range(n) for j in range(i,n)]
    pos = {pair:t for t,pair in enumerate(ij)}
    mon = [sum(1<<t for t,(i,j) in enumerate(ij) if (x>>i)&(x>>j)&1)
           for x in range(1<<n)]
    Id = [1<<i for i in range(n)]
    J = [x if i in starts else x^(x>>1) for i,x in enumerate(Id)]
    def pullcols(g):
        return [mon[g[i]] if i==j else mon[g[i]^g[j]]^mon[g[i]]^mon[g[j]]
                for i,j in ij]
    free, basis = kernel([r^(1<<t) for t,r in enumerate(pullcols(J))], len(ij))
    d = len(free)
    def pack(q):
        return sum(((q>>j)&1)<<i for i,j in enumerate(free))
    def induced(g):
        rows = [pullcols_g for pullcols_g in pullcols(g)]
        return [sum(((rows[t]&v).bit_count()%2)<<j for j,t in enumerate(free)) for v in basis]
    def expand(v):
        q = 0
        while v:
            a = v & -v
            q ^= basis[a.bit_length()-1]
            v ^= a
        return q
    def sign(q):
        return 1 if sum((q&m).bit_count()&1 for m in mon) < (1<<n)/2 else -1
    def soc(q):
        return sum((((mon[(1<<i)^(1<<j)]^mon[1<<i]^mon[1<<j]) & q).bit_count()%2) << (a*k+b)
                   for a,i in enumerate(starts) for b,j in enumerate(heads))
    socvals = xtab([soc(v) for v in basis], np.uint32)
    good = invertible(k)[socvals]
    del socvals
    labels = np.zeros(1<<d, dtype=np.int16)
    transforms = set()
    for a,(i,li) in enumerate(zip(starts,p)):
        for b,(j,lj) in enumerate(zip(starts,p)):
            for h in range(min(li,lj)):
                # Send head of chain a to itself plus level h of chain b.
                if a==b and h==li-1:
                    continue
                g = Id.copy()
                for off in range(h+1):
                    g[i+li-1-off] ^= 1<<(j+h-off)
                T = tuple(induced(g))
                if any(c != 1<<u for u,c in enumerate(T)):
                    transforms.add(T)
    cut = d//2
    mask = (1<<cut)-1
    tabs = [(xtab(T[:cut],np.uint32),xtab(T[cut:],np.uint32)) for T in sorted(transforms)]
    orbits = [None]
    for v0 in np.flatnonzero(good):
        if labels[v0]:
            continue
        v = int(v0)
        q = expand(v)
        label = len(orbits)
        labels[v] = label
        front = np.array([v],dtype=np.uint32)
        size = 1
        while front.size:
            lo,hi = front & mask, front >> cut
            new = []
            for l,h in tabs:
                y = l[lo]^h[hi]
                y = y[labels[y]==0]
                if y.size:
                    labels[y] = label
                    new.append(y)
                    size += y.size
            if not new:
                break
            front = np.concatenate(new)
        orbits.append((v,q,sign(q),size))
    assert sum(o[3] for o in orbits[1:]) == int(good.sum())
    hits = set()
    if all(m%2==0 for m in Counter(p).values()):
        S = Id.copy()
        for a in range(0,k,2):
            assert p[a]==p[a+1]
            for j in range(p[a]):
                x,y = starts[a]+j,starts[a+1]+j
                S[x],S[y] = Id[y],Id[x]^Id[y]
        T = induced(S)
        rows = [sum((((c^(1<<i))>>j)&1)<<i for i,c in enumerate(T)) for j in range(d)]
        _, fixed = kernel(rows,d)
        hits = set(map(int,np.unique(labels[xtab(fixed,np.uint32)])))-{0}
        assert len(hits)==1
    # With a nonsingular fixed summand, changing its complement permits
    # adding any invariant linear form to Q_W. Group these refinements.
    parent = list(range(len(orbits)))
    def root(i):
        while parent[i]!=i:
            i = parent[i]
        return i
    for i,(v,q,s,L) in enumerate(orbits[1:],1):
        for j in heads:
            z = int(labels[v^pack(1<<pos[j,j])])
            assert z
            x,y = root(i),root(z)
            parent[max(x,y)] = min(x,y)
    return orbits, hits, [root(i) for i in range(len(orbits))]

# Output row: (non-singleton block lengths, packed Q_W in hex,
# |C_O(u)|, hit). Singleton count is determined by the dimension.
U = defaultdict(list)
U[0,1] = [((), '0', 1, True)]
for n in range(2,11,2):
    for s in (1,-1):
        U[n,s].append(((), '0', OC(n,s), s==(-1)**(n//2)))
for w in range(4,11,2):
    for p in parts(w):
        if len(p)%2:
            continue
        orbits,hits,roots = classify(p)
        for n in range(w,11,2):
            b = n-w
            cen = glcen((1,)*b+p)
            for s in (1,-1):
                mass = Counter()
                hit = set()
                for i,(v,q,sw,L) in enumerate(orbits[1:],1):
                    st = s*sw
                    if not b and st<0:
                        continue
                    j = roots[i] if b else i
                    mass[j] += L * (GL(b)//OC(b,st)) * 2**(b*len(p))
                    if i in hits and st==(-1)**(b//2):
                        hit.add(j)
                for j,num in mass.items():
                    assert cen%num==0
                    U[n,s].append((p,hex(orbits[j][1]),cen//num,j in hit))
for (n,s),rows in sorted(U.items()):
    unip = sum(Fraction(OC(n,s),c) for _,_,c,_ in rows)
    assert unip == 2**((n//2)*(n-2)) if n else unip==1
    print((n,s), rows)
```

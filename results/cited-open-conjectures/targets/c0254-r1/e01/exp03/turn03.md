```python
from collections import Counter
import numpy as np

O = [(i,(i+1)%5) for i in range(5)]
I = [(5+i,5+(i+2)%5) for i in range(5)]
E = O + I + [(3,8),(4,9)]
endbits = [(1<<u)|(1<<v) for u,v in E]
def bits(a):
    while a:
        t = a & -a
        yield t.bit_length()-1
        a ^= t

# First leave all forwarded spokes ordinary. A table weight is a bitset
# indexed by the number of black original vertices (caps contribute D=0).
ports = (5,6,7,0,1,2)
cost = [sum(1<<ports[j] for j in bits(z)) for z in range(64)]
allow = [sum(1<<z for z,d in enumerate(cost) if not d&u) for u in range(1024)]
spins = []
for c in range(1024):
    a,b = c&7,(c>>5)&7
    same = sum(1<<j for j,(u,v) in enumerate(E) if not (((c>>u)^(c>>v))&1))
    pairs = [(((b^7)^(z&7))+8*b, a+8*((a^7)^(z>>3))) for z in range(64)]
    spins.append((same,1<<c.bit_count(),pairs))

def internal(mask):
    T = [[0]*64 for _ in range(64)]
    for same,w,pairs in spins:
        busy = 0
        for j in bits(same & ~mask):
            if busy & endbits[j]:
                break
            busy |= endbits[j]
        else:
            used = {busy}
            for j in bits(mask & ~same):
                u,v = E[j]
                used = {d|t for d in used for t in (1<<u,1<<v) if not d&t}
                if not used:
                    break
            ok = 0
            for d in used:
                ok |= allow[d]
            for z in bits(ok):
                x,y = pairs[z]
                T[x][y] |= w
    return np.array(T,dtype=np.uint16)

# A forwarded edge belongs to its source cell. On a decorated forwarded
# spoke, the old outgoing pair (a,t) specifies outer color and midpoint
# color. The actual boundary pair is (t,b), midpoint and next inner color.
# Exclude exactly a=t=b. The source already charged a=t; the destination
# charges t=b. An ordinary spoke retains boundary pair (a,t).
pre = []
for f in range(8):
    groups = [[] for _ in range(64)]
    for old in range(64):
        a,t = old&7,old>>3
        neighbor = (a & (7^f)) | (t & f)
        for b in range(8):
            if (b^t) & (7^f):
                continue
            if f & ~(a^t) & ~(b^t):
                continue
            groups[neighbor+8*b].append(old)
    assert all(groups)
    width = max(map(len,groups))
    pre.append(np.array([g+[g[0]]*(width-len(g)) for g in groups]))

# Exact sumset lookup for two single-cell black-count supports.
L = np.zeros((2048,2048),dtype=np.uint32)
v = np.arange(2048,dtype=np.uint32)
for a in range(1,2048):
    t = a & -a
    L[a] = L[a^t] | (v << (t.bit_length()-1))
def squarecols(T,ix):
    return np.bitwise_or.reduce(L[T[:,:,None],T[:,ix][None,:,:]],axis=1)
def diag2(T):
    return np.bitwise_or.reduce(L[T,T.T],axis=1)

P = internal(0)
P2 = squarecols(P,np.arange(64))
px = np.flatnonzero(P2.diagonal() & (1<<10))
assert len(px)==10

# Given the plain segment's support from x to y, precompute exactly which
# return weights y to x would close at the requested total imbalance.
targets = (-2,0,2)
need = {}
for p,A in enumerate((P,P2),1):
    A = A[px,:].T.astype(np.uint32)
    for q in (1,2):
        for d in targets:
            k = 5*(p+q)+d//2
            V = np.zeros_like(A)
            for j in range(10*q+1):
                if 0 <= k-j <= 10*p:
                    V |= ((A >> (k-j)) & 1) << j
            need[p,q,d] = V

stats, axis = Counter(), Counter()
ranges, failures = {}, []
for extra in range(128):
    base = internal(31+(extra<<5))
    for f in range(8):
        Q = np.bitwise_or.reduce(base[:,pre[f]],axis=2)
        if f==0:
            assert np.array_equal(Q,base)
        diag = diag2(Q)
        pump = (diag & (1<<10)) != 0
        for q,H in enumerate((Q[:,px],squarecols(Q,px)),1):
            for p in (1,2):
                Ds = []
                for d in targets:
                    count = np.count_nonzero(pump[:,None] & ((H & need[p,q,d]) != 0))
                    key = (p,q,d)
                    l,h = ranges.get(key,(4097,0))
                    ranges[key] = (min(l,int(count)),max(h,int(count)))
                    if count:
                        Ds.append(d)
                stats[p,q,tuple(Ds)] += 1
                if not Ds:
                    failures.append((extra,f,p,q))
        for q,Z in enumerate((Q.diagonal(),diag),1):
            Ds = tuple(d for d in targets if np.any(Z[pump] & (1<<(5*q+d//2))))
            axis[q,Ds] += 1

print("positive runs, pump-certified target slices: mask multiplicities",sorted(stats.items()))
print("number of pumpable junction pairs: min,max across masks by (p,q,D)",sorted(ranges.items()))
print("unresolved positive-run residues:",len(failures),failures[:20])
print("decorated-only boundary case, pump-certified slices:",sorted(axis.items()))
for p,Z in enumerate((P.diagonal(),P2.diagonal()),1):
    print("plain-only base",p,"pump-certified slices",
          [d for d in targets if np.any(Z[px] & (1<<(5*p+d//2)))])
```

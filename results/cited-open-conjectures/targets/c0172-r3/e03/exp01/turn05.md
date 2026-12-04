```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import perm
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Exhaust arbitrary disks on both sides of a three-vertex path. Record not
# only whether joins pass, but which seam equality patterns are unavoidable
# alternatives. No seam colors are prescribed in deciding acceptance.
start = monotonic()
P = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def generate(m,t):
    if m == 2:
        if not t:
            yield ()
        return
    for q in range(1,m-1):
        for j in range(t+1):
            L = (*range(q+1), *range(m,m+j))
            R = (*range(q,m), *range(m+j,m+t))
            for a in disks(q+1,j):
                fa = ((0,q,m-1),) + tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    yield fa + tuple(tuple(R[v] for v in f) for f in b)
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                yield ((0,m-1,m),) + a

@lru_cache(None)
def small(m,t):
    return tuple(generate(m,t))

def disks(m,t):
    return small(m,t) if m+t <= 9 else generate(m,t)

def adj(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z ^ (1<<v)
    return N

pc = np.array([v.bit_count() for v in range(16)],dtype=np.uint8)
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

H = (1,5,25)
unit = (1<<125)-1
ideal = [0]*125
for row in product(range(5),repeat=3):
    down = [range(5) if t==4 else (0,t) if t else (0,) for t in row]
    ideal[sum(a*b for a,b in zip(row,H))] = sum(
        1<<sum(a*b for a,b in zip(s,H)) for s in product(*down))

def make_engine(n):
    k = n-3
    I = np.arange(4**k,dtype=np.uint32)
    M = np.zeros((1<<k,len(I)),dtype=np.uint8)
    for s in range(1,1<<k):
        b = s&-s
        M[s] = M[s^b] | np.left_shift(np.uint8(1),((I>>(2*(b.bit_length()-1)))&3).astype(np.uint8))
    U = (1<<len(I))-1
    @lru_cache(None)
    def good(s,g,r):
        return pack(pc[M[s]|g]>=r)
    @lru_cache(None)
    def axis(s,g,c):
        z = M[s]|g
        hi = pack(pc[z]>=3)
        lo = pack(z==(1<<c))
        mid = [pack(z==((1<<c)|(1<<j))) for j in range(4) if j!=c]
        return (hi,*(hi|a for a in mid),lo,*(lo|a for a in mid))
    tables = []
    for w in P:
        known = [0]*8
        for s in range(1,8):
            b = s&-s
            known[s] = known[s^b] | (1<<w[b.bit_length()-1])
        ok = [good(s>>3,known[s&7],min(3,s.bit_count())) for s in range(1<<n)]
        axes = [[axis(s>>3,known[s&7],w[h]) if s&(1<<h) else None for s in range(1<<n)]
                for h in (1,0)]
        tables.append((ok,*axes))
    def signature(N):
        a,b,c,*off = N
        off.sort(key=int.bit_count)
        sig = 0
        for wi,(ok,A,B) in enumerate(tables):
            S = U
            for v in off:
                S &= ok[v]
                if not S:
                    break
            if not S:
                continue
            axes = (A[a],B[b],A[c])
            if S & axes[0][0] & axes[1][0] & axes[2][0]:
                sig |= unit << (125*wi)
                continue
            rows = 0
            while S:
                W = D = S
                idx = 0
                for h,ax in zip(H,axes):
                    if (v := W&ax[0]):
                        W = v
                        idx += 4*h
                    elif (v := W&ax[1]):
                        W = v
                        D &= ax[5]
                        idx += h
                    elif (v := W&ax[2]):
                        W = v
                        D &= ax[6]
                        idx += 2*h
                    elif (v := W&ax[3]):
                        W = v
                        D &= ax[7]
                        idx += 3*h
                    else:
                        D &= ax[4]
                assert D
                rows |= ideal[idx]
                S ^= D
            sig |= rows << (125*wi)
        return sig
    return signature

# At each site both masks contain a fixed path-neighbor color. Below size
# three there are only the singleton and three pairs. Keep the product
# downset of the realized joint rows, which preserves the exact join.
slice0 = [sum(1<<j for j in range(625) if (j%125//h)%5==0) for h in H]
def opposite(s):
    for h,mask in zip(H,slice0):
        u,a,b,c,z = [(s>>(i*h))&mask for i in range(5)]
        s = z | ((b|c|z)<<h) | ((a|c|z)<<(2*h)) | ((a|b|z)<<(3*h)) | ((u|a|b|c|z)<<(4*h))
    return s

def add(group,s,F):
    if not any((t&s)==t for t,_ in group):
        group[:] = [(t,f) for t,f in group if (t&s)!=s]
        group.append((s,F))

# Keep only complete rim strata if the time budget binds.
basis,counts,coverage = {},Counter(),{}
stopped = False
for n in (8,9,10,11):
    classify = make_engine(n)
    for m in range(n,2,-1):
        local = [list(basis.get((n,ch),())) for ch in range(2)]
        num = [0,0]
        for j,F in enumerate(disks(m,n-m)):
            if j%256==0 and monotonic()-start>235:
                stopped = True
                break
            N = adj(F,n)
            ch = int(bool(N[0]&4))
            num[ch] += 1
            add(local[ch],classify(N),F)
        if stopped:
            break
        for ch in range(2):
            basis[n,ch] = local[ch]
            counts[n,ch] += num[ch]
        coverage[n] = m
        if n==11 or m==3:
            print("completed",n,"rim >=",m,"cumulative side count",
                  counts[n,0]+counts[n,1],"minimal profiles",
                  [len(local[ch]) for ch in range(2)],flush=True)
    del classify
    if stopped:
        break

def independently(na,F,nb,G):
    G = tuple(tuple(v if v<3 else v+na-3 for v in f) for f in G)
    faces = F+G
    n = na+nb-3
    N = adj(faces,n)
    mult = Counter(e for f in faces for e in combinations(sorted(f),2))
    import networkx as nx
    graph = nx.Graph(list(mult))
    rim = nx.Graph([e for e,d in mult.items() if d==1])
    assert set(mult.values())=={1,2} and n-len(mult)+len(faces)==1
    assert nx.check_planarity(graph)[0] and nx.is_biconnected(graph)
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    x = lambda v,k:1+4*v+k
    with Solver(name='g3') as sol:
        for v in range(n):
            sol.add_clause([x(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-x(v,j),-x(v,k)])
            for T in combinations(range(4),min(3,N[v].bit_count())-1):
                sol.add_clause([x(u,k) for u in range(n) if N[v]&(1<<u)
                                for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_valid_colorings=0,faces=faces)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if x(v,k) in model) for v in range(n)]
        seen = [len({c[u] for u in range(n) if N[v]&(1<<u)}) for v in range(n)]
        assert all(t>=min(3,d.bit_count()) for t,d in zip(seen,N))
        return dict(coloring=''.join(map(str,c)),neighbor_color_counts=seen,deficit=0)

def name(q):
    return [''.join(map(str,w)) for i,w in enumerate(P) if q&(1<<i)]

best = None
for na in sorted(coverage):
    for nb in sorted(coverage):
        if na>nb or na+nb-3<16:
            continue
        tested = excluded = minimal_joins = 0
        supports = set()
        for ca,cb in product(range(2),repeat=2):
            if na==nb and ca>cb:
                continue
            x,y = counts[na,ca],counts[nb,cb]
            nr = x*(x+1)//2 if (na,ca)==(nb,cb) else x*y
            if ca&cb:
                excluded += nr
                continue
            tested += nr
            BB = [(opposite(s),f) for s,f in basis[nb,cb]]
            for i,(s,F) in enumerate(basis[na,ca]):
                for d,G in (BB[:i+1] if (na,ca)==(nb,cb) else BB):
                    minimal_joins += 1
                    ov = s & d
                    q = sum(1<<k for k in range(5) if (ov>>(125*k))&unit)
                    if not q:
                        print("EMPTY JOIN",na,F,nb,G,independently(na,F,nb,G),flush=True)
                        raise SystemExit
                    supports.add(q)
                    if best is None or q.bit_count()<best[0]:
                        best = (q.bit_count(),na,F,nb,G,q)
        minimal = [q for q in sorted(supports) if not any(t!=q and t&q==t for t in supports)]
        print(dict(side_orders=(na,nb),min_rims=(coverage[na],coverage[nb]),
                   eligible_unordered_aligned_pairs=tested,excluded_shared_chord=excluded,
                   minimal_profile_joins=minimal_joins,
                   inclusion_minimal_feasible_pattern_sets=list(map(name,minimal))),flush=True)

# Independently count the tight example using uncompressed exact mask rows
# WITH multiplicities; restore all labeled seam words by the falling factorial.
_,na,F,nb,G,q = best
def raw(n,faces,w):
    N = adj(faces,n)
    I = np.arange(4**(n-3),dtype=np.uint32)
    c = [np.full(len(I),v,dtype=np.uint8) for v in w] + [
        ((I>>(2*i))&3).astype(np.uint8) for i in range(n-3)]
    bits = [np.left_shift(np.uint8(1),v) for v in c]
    masks = [np.bitwise_or.reduce([bits[i] for i in range(n) if s&(1<<i)]) for s in N]
    good = np.logical_and.reduce([pc[masks[i]]>=min(3,N[i].bit_count()) for i in range(3,n)])
    z = sum(masks[i][good].astype(np.uint16)<<(4*i) for i in range(3))
    return np.unique(z,return_counts=True)
z = np.arange(4096,dtype=np.uint16)
ok = np.logical_and.reduce([pc[(z>>(4*i))&15]>=3 for i in range(3)])
nums = []
for w in P:
    L,l = raw(na,F,w)
    R,r = raw(nb,G,w)
    nums.append(perm(4,len(set(w)))*sum(int(b)*int(r[ok[a|R]].sum()) for a,b in zip(L,l)))
assert sum(1<<i for i,v in enumerate(nums) if v)==q
print(dict(tight_sides=(F,G),side_orders=(na,nb),path=(0,1,2),
           exact_labeled_counts_by_pattern=dict(zip(name(31),nums)),
           unrestricted_valid_colorings=sum(nums),independent=independently(na,F,nb,G)),flush=True)
```

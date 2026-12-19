```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def maximal(B):
    full = (1 << len(B))-1
    def visit(m,p,x):
        if not (p|x):
            yield m
            return
        pivot = max(bits(p|x), key=lambda v:(B[v]&p).bit_count())
        for i in bits(p & ~B[pivot]):
            b = 1 << i
            yield from visit(m|b,p&B[i],x&B[i])
            p ^= b
            x |= b
    return tuple(visit(0,full,0))

def kind(B):
    h = len(B)
    full = (1<<h)-1
    F = tuple(full ^ (1<<i) ^ B[i] for i in range(h))
    K = maximal(F)
    @lru_cache(None)
    def interval(rem,seen):
        if not rem:
            return True
        future = 0
        for j in bits(rem):
            future |= K[j]
        active = seen & future
        return any(not active & ~K[j] and interval(rem^(1<<j),seen|K[j])
                   for j in bits(rem))
    I = interval((1<<len(K))-1,0)
    # Krausz edge-clique partitions; no bag belongs to >2 symbol cliques.
    blocks = {}
    R = 0
    for M in K:
        m = M
        while m:
            if m.bit_count()>1 and m not in blocks:
                E = sum(1<<(h*i+j) for i,j in combinations(bits(m),2))
                blocks[m] = E
                R |= E
            m = (m-1)&M
    by = {b:[(m,e) for m,e in blocks.items() if e>>b&1] for b in bits(R)}
    @lru_cache(None)
    def pair(r,one,two):
        if not r:
            return True
        return any(not e&~r and not m&two and pair(r^e,one|m,two|(m&one))
                   for m,e in by[(r&-r).bit_length()-1])
    return I,pair(R,0,0)

def canon(B):
    # Equitable refinement and individualization, skipping interchangeable twins.
    h = len(B)
    def rec(cells):
        while True:
            new = []
            for c in cells:
                g = {}
                for i in bits(c):
                    key = tuple((B[i]&m).bit_count() for m in cells)
                    g[key] = g.get(key,0)|(1<<i)
                new.extend(g[k] for k in sorted(g))
            if len(new)==len(cells):
                break
            cells = new
        for j,c in enumerate(cells):
            reps = []
            for i in bits(c):
                if not any(not (B[i]^B[v]) & ~((1<<i)|(1<<v)) for v in reps):
                    reps.append(i)
            if len(reps)>1:
                return min(rec(cells[:j]+[1<<i,c^(1<<i)]+cells[j+1:]) for i in reps)
        order = [i for c in cells for i in bits(c)]
        return tuple(sum(1<<j for j,v in enumerate(order) if B[u]>>v&1) for u in order)
    return rec([(1<<h)-1])

@lru_cache(None)
def pop(h):
    return np.fromiter((i.bit_count() for i in range(1<<h)),np.int16,count=1<<h)

rows = {}
def test(B,group):
    r = rows.setdefault(group,Counter())
    r["quotients"] += 1
    h = len(B)
    full = (1<<h)-1
    K = maximal(B)
    gaps = {B[i]&B[j] for i,j in combinations(range(h),2) if not B[i]>>j&1}
    U = sum(1<<i for i in range(h) if (B[i]|1<<i)==full)
    # Every role has external clique weight >=s. For a nonuniversal
    # quotient role use an interbag nonedge. For a universal quotient
    # role its bag has no universal vertex in a reduced host, so the
    # linear forest has two nonneighbors with no internal common neighbor.
    queries = set(B)|gaps
    def opts(M):
        a = {m&M for m in K}
        return tuple(x for x in a if not any(x!=y and x&y==x for y in a))
    Kq = {M:opts(M) for M in queries}
    upper = min([2*max(m.bit_count() for m in K)-1]+
                [2*max(m.bit_count() for m in a) for a in Kq.values()])
    if upper<4:
        return
    r["possible at all-double weights"] += 1
    # If even the singleton host is too expensive at maximum s and every
    # new vertex costs >=s+1, no weight expansion can win. Check EACH s.
    D = [b.bit_count() for b in B]
    joins = sum(D)//2
    def rhs(s,m):
        return s*(s-1)//2+s*m+m//2+2*(m%2)
    if min(D)>=upper+1 and all(
        min(joins+min(D)*t-rhs(s,h+t-s) for t in (max(0,s+4-h),max(0,s+4-h)+1))>=0
        for s in range(4,upper+1)):
        r["singleton cost prune"] += 1
        return
    # For weight 1 the minimum bag is K1, for weight 2 it is K2.
    # A universal quotient role needs one additional isolate in BOTH
    # cases to avoid a universal host vertex. Further vertices may all
    # be isolates. These are exact minima at the original multiplicities.
    p = pop(h)
    base_deg = [D[i]+(B[i]&U).bit_count() for i in range(h)]
    base_E = sum((1+((U>>i)&1))*base_deg[i] for i in range(h))//2
    for lo in range(0,1<<h,8192):
        X = np.arange(lo,min(1<<h,lo+8192),dtype=np.int32)
        def om(M):
            a = K if M==full else Kq[M]
            return np.maximum.reduce([m.bit_count()+p[X&m] for m in a])
        top = om(full)
        up = top-1
        for M in queries:
            up = np.minimum(up,om(M))
        ok = up>=np.maximum(4,top-3)
        if not np.any(ok):
            continue
        X,top,up = X[ok],top[ok],up[ok]
        n0 = h+U.bit_count()+p[X].astype(np.int32)
        E = np.full(X.size,base_E,np.int32)
        d = np.full(X.size,10000,np.int32)
        for i in range(h):
            E += ((X>>i)&1)*(1+base_deg[i]+p[X&B[i]&((1<<i)-1)])
            d = np.minimum(d,base_deg[i]+p[X&B[i]])
        for s in range(4,upper+1):
            sel = (up>=s)&(top<=s+3)
            if not np.any(sel):
                continue
            assert np.all(d[sel]>=s+1)
            t0 = np.maximum(0,s+4-n0)
            # At any fixed t the exact relaxed minimum is E+d*t:
            # put all extra isolates into a single cheapest bag. For
            # fixed parity, increasing t by two raises surplus by >=1.
            V = np.minimum.reduce([E+d*t-rhs(s,n0+t-s) for t in (t0,t0+1)])
            r["weight,s profiles after prunes"] += int(sel.sum())
            r["zero relaxed minima after prunes"] += int((sel&(V==0)).sum())
            strict = sel&(V<0)
            num = int(strict.sum())
            if num and not r["strict minima"]:
                j = int(np.flatnonzero(strict)[0])
                t = min((int(t0[j]),int(t0[j]+1)),
                        key=lambda t:int(E[j]+d[j]*t-rhs(s,int(n0[j])+t-s)))
                dest = min(range(h),key=lambda i:base_deg[i]+(B[i]&int(X[j])).bit_count())
                print("FIRST STRICT RELAXED PROFILE, not yet saturation:",
                      group,B,"double mask",int(X[j]),"s,n,E,delta,dest,extra",
                      s,int(n0[j])+t,int(E[j]+d[j]*t),int(V[j]),dest,t,flush=True)
            r["strict minima"] += num

atlas = nx.graph_atlas_g()
seen = set()
classes = Counter()
for Q in atlas:
    if len(Q)!=7 or not nx.is_connected(Q):
        continue
    B = tuple(sum(1<<j for j in Q[i]) for i in range(7))
    if not any(kind(B)):
        continue
    # Every connected eight-role quotient has a connected one-vertex
    # deletion; representability is hereditary under role deletion.
    for M in range(1,128):
        b = canon(tuple(a|(((M>>i)&1)<<7) for i,a in enumerate(B))+(M,))
        if b in seen:
            continue
        seen.add(b)
        k = kind(b)
        if any(k):
            classes[k] += 1
            test(b,"all order 8")
print("order-8 isomorphism classes by (interval,pair)",dict(classes),flush=True)
print("order-8 budget results",dict(rows.get("all order 8",{})),flush=True)

def disjointness(L):
    return tuple(sum(1<<j for j,b in enumerate(L) if not a&b) for a in L)
# All pair labels on <=7 symbols, with >8 bags. Used symbols form a
# simple root graph with no isolated vertices. The atlas includes them all.
for Q in atlas:
    if Q.number_of_edges()<=8 or any(d==0 for _,d in Q.degree()):
        continue
    test(disjointness([(1<<i)|(1<<j) for i,j in Q.edges()]),"pair, <=7 symbols, >8 bags")
print("larger pair-label results",dict(rows.get("pair, <=7 symbols, >8 bags",{})),flush=True)
# All subsets of the 15 nonempty closed integer intervals on [1,5],
# with >8 bags. Repeated labels merge by disjoint union of path forests.
L0 = [((1<<(j-i+1))-1)<<i for i in range(5) for j in range(i,5)]
for h in range(9,16):
    for L in combinations(L0,h):
        test(disjointness(L),"interval, [1,5], >8 bags")
print("larger interval-label results",dict(rows.get("interval, [1,5], >8 bags",{})))

# Identify the previous best supposed closure repair independently.
# 0,1,2 are universal, 3 is the defective center, 4=x,5=y,6=z,
# 7,8 form the matching. J=3 joins both 7,8 to x and y.
B = [0]*9
edges = set(combinations(range(3),2)) | {(i,j) for i in range(3) for j in range(3,9)}
edges |= {(3,5),(4,5),(5,6),(7,8)} | {(i,j) for i in (4,5) for j in (7,8)}
for i,j in edges:
    B[i] |= 1<<j
    B[j] |= 1<<i
def exact(A):
    best = -1
    for S in combinations(range(9),4):
        M = sum(1<<i for i in S)
        deg = sorted((A[i]&M).bit_count() for i in S)
        if sum(deg)<8 and deg!=[1,1,2,2]:
            continue
        W = A[S[0]]&A[S[1]]&A[S[2]]&A[S[3]]
        C = W
        while C:
            if C.bit_count()>best and all(not C&~(A[i]|1<<i) for i in bits(C)):
                best = C.bit_count()
            C = (C-1)&W
        best = max(0,best)
    return best
print("closest repair: universals,E,RHS,L",list(i for i in range(9) if B[i].bit_count()==8),
      len(edges),30,exact(B))
for i,j in combinations(range(9),2):
    if not B[i]>>j&1:
        A = B.copy()
        A[i] |= 1<<j
        A[j] |= 1<<i
        print("insert",i,j,"L =",exact(A))
```

```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import networkx as nx

# Extend the arbitrary-pendant-forest test to every cyclic 2-core of
# orders 8 and 9 and rank >=5. Seek gaps below 13/16, slightly above
# the previous rank>=5 minimum. All pruning uses integer lower bounds.
Q = 1 << 48
cut = 13*Q//16
W = [0]+[isqrt(Q*Q//p) for p in range(1,101)]
bits = [tuple(i for i in range(10) if m>>i&1) for m in range(1024)]
cnt, best = Counter(), {}

@lru_cache(None)
def term(p):
    h = max(i for i in range(1,isqrt(p)+1) if p%(i*i)==0)
    return p//(h*h), Fraction(h,p)

def coeff(P,r):
    b = Counter({1: Fraction(-r)})
    for p in P:
        s,f = term(p)
        b[s] += f
    return {s:f for s,f in sorted(b.items()) if f}

def record(n,A,a,S,P,r):
    z = sum(W[p] for p in P)-r*Q
    if z>=cut:
        return
    assert z+len(P)<=cut or not coeff(P, r+Fraction(13,16))
    key = n, ("bare" if not S and a<0 else "leaves" if a<0 else "2-arm")
    cnt[key,"near-minimal profiles"] += 1
    if key in best:
        zo,Po,ro,*_ = best[key]
        if z>=zo+len(Po):
            return
        if z+len(P)>zo:
            assert coeff(P,r)==coeff(Po,ro)
            return
    best[key] = z,P,r,A,a,S

# Deduplicate order 8 by exact individualization/refinement. Only the
# last order uses repeated representatives; completeness needs no
# isomorphism assumptions about them.
def canon(A):
    def go(part):
        while True:
            nxt = []
            for block in part:
                groups = {}
                for v in bits[block]:
                    sig = tuple((A[v]&b).bit_count() for b in part)
                    groups[sig] = groups.get(sig,0) | 1<<v
                nxt.extend(groups[k] for k in sorted(groups))
            if len(nxt)==len(part):
                break
            part = nxt
        for b in part:
            if b&(b-1):
                i = part.index(b)
                codes,seen = [],[]
                for v in bits[b]:
                    if any((A[v]^A[u]) & ~((1<<v)|(1<<u)) == 0 for u in seen):
                        continue
                    seen.append(v)
                    codes.append(go(part[:i]+[1<<v,b^(1<<v)]+part[i+1:]))
                return min(codes)
        return tuple(sum(1<<j for j,b in enumerate(part) if A[bits[x][0]]&b)
                     for x in part)
    return go([(1<<len(A))-1])

def extend(A, mink):
    n = len(A)
    d = tuple(x.bit_count() for x in A)
    for k in range(mink,min(n,min(d)+1)+1):
        need = sum(1<<i for i in range(n) if d[i]<k)
        if need.bit_count()>k:
            continue
        for s in masks[n,k]:
            if s&need==need:
                yield tuple(x|(((s>>i)&1)<<n) for i,x in enumerate(A))+(s,)

masks = {(n,k):[s for s in range(1<<n) if s.bit_count()==k]
         for n in (7,8) for k in range(n+1)}
eight = set()
for H in nx.graph_atlas_g():
    if len(H)==7:
        A = tuple(sum(1<<j for j in H[i]) for i in range(7))
        eight.update(canon(B) for B in extend(A,0))
assert len(eight)==12346

def test(A):
    n = len(A)
    d = [x.bit_count() for x in A]
    if min(d)<2 or sum(d)//2-n+1<5:
        return
    full = (1<<n)-1
    E = tuple((i,j) for i,x in enumerate(A) for j in bits[x&((1<<i)-1)])
    P0 = tuple(d[i]*d[j] for i,j in E)
    z0 = sum(W[p] for p in P0)
    def grow(b):
        v = b
        for i in bits[b]:
            v |= A[i]
        return v
    v = d.index(max(d))
    b = A[v]|1<<v
    upper = 1
    while b!=full:
        bb = grow(b)
        if bb==b:
            return
        upper += 1
        b = bb
    cnt[n,"connected core representatives"] += 1

    # Adding a leaf at unused root degree d<=8 costs at least
    # (1-1/sqrt(2))/sqrt(d+1) + (sqrt(d+1)-sqrt(d))/sqrt(2) > 1/5:
    # all its old neighbors still have degree >=2. A two-edge arm
    # costs >=(1+sqrt(d+1)-sqrt(d))/sqrt(2)>4/5. Radius can rise
    # by two only with both types: a solitary 2-arm raises it by at
    # most one (move an old center one step toward the support).
    if z0-(upper+1)*Q >= cut:
        return

    ds, ecc = [],[]
    for i in range(n):
        row,b,t = [0]*n,1<<i,0
        while b!=full:
            bb = grow(b)
            t += 1
            for j in bits[bb^b]:
                row[j] = t
            b = bb
        ds.append(row)
        ecc.append(t)
    if z0-(min(ecc)+1)*Q>=cut:
        return
    cnt[n,"cores requiring support search"] += 1
    for a in range(-1,n):
        D = d.copy()
        ex = ecc if a<0 else [max(e,row[a]+2) for e,row in zip(ecc,ds)]
        r = min(ex)
        if a>=0:
            D[a] += 1
        P = tuple(D[i]*D[j] for i,j in E)+(() if a<0 else (2*D[a],2))
        z = sum(W[p] for p in P)
        record(n,A,a,0,P,r)
        if z-(r+1)*Q+Q//5>=cut:
            continue
        # A core center always exists with arm lengths <=2. To raise
        # the radius, added leaves must hit the farthest core vertices
        # of every old core center. Only minimal hitting sets matter.
        allowed = full if a<0 else full^(1<<a)
        rows = {sum(1<<j for j,x in enumerate(row) if x==r)&allowed
                for ev,row in zip(ex,ds) if ev==r}
        if 0 in rows:
            continue
        covers = {0}
        for row in sorted(rows,key=int.bit_count):
            cand = {s for s in covers if s&row}
            cand.update(s|1<<j for s in covers if not s&row for j in bits[row])
            covers = set()
            for s in sorted(cand,key=int.bit_count):
                if z-(r+1)*Q+s.bit_count()*(Q//5)<cut and not any(s&t==t for t in covers):
                    covers.add(s)
        for s in covers:
            ds1 = [x+((s>>i)&1) for i,x in enumerate(D)]
            P1 = tuple(ds1[i]*ds1[j] for i,j in E)+tuple(ds1[i] for i in bits[s])
            if a>=0:
                P1 += (2*ds1[a],2)
            record(n,A,a,s,P1,r+1)

for A in sorted(eight):
    test(A)
    for B in extend(A,2):
        test(B)
print("counts",dict(cnt))
for key,(_,P,r,A,a,S) in sorted(best.items()):
    H = nx.Graph()
    H.add_edges_from((i,j) for i,x in enumerate(A) for j in bits[x] if i<j)
    G = H.copy()
    for i in bits[S]:
        G.add_edge(i,len(G))
    if a>=0:
        t = len(G)
        nx.add_path(G,[a,t,t+1])
    assert nx.radius(G)==r
    assert Counter(P)==Counter(G.degree(i)*G.degree(j) for i,j in G.edges())
    print(key,"min gap",coeff(P,r),"core",sorted(H.edges()),"2-arm",a,
          "leaf supports",bits[S],"radius",r,"products",dict(sorted(Counter(P).items())))
```

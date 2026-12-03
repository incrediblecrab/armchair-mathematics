```python
from collections import Counter
from functools import cache
from itertools import combinations, product
import networkx as nx

def edge(u,v):
    return min(u,v), max(u,v)

def mask(xs):
    return sum(1 << x for x in xs)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def adj(n, es):
    a = [0]*n
    for u,v in es:
        a[u] |= 1<<v
        a[v] |= 1<<u
    return a

def matching(a):
    @cache
    def p(s):
        if not s:
            return 1
        b = s & -s
        t = s ^ b
        return sum(p(t ^ (1<<j)) for j in bits(t & a[b.bit_length()-1]))
    return p

# Complete the D=B census, including c=5 and the upper bound on the
# codegree of xy. Every common neighbor outside B consumes one of the
# three spare incidences of x, so d_B(y) <= c <= d_B(y)+3.
census = Counter()
for h in nx.graph_atlas_g():
    if len(h) != 7:
        continue
    p = matching(adj(7,nx.complement(h).edges()))
    D = {i for i in h if p(127 ^ (1<<i))}
    roots = {y for y in D if h.degree(y)<=5 and all(h.degree(b)<=4 for b in h if b!=y)}
    if not roots:
        continue
    orbit = {y:{y} for y in roots}
    for perm in nx.algorithms.isomorphism.GraphMatcher(h,h).isomorphisms_iter():
        for y in roots:
            orbit[y].add(perm[y])
    for y in roots:
        if y != min(orbit[y]):
            continue
        r = [4+(i==y)-h.degree(i) for i in h]
        for c in range(h.degree(y),min(5,h.degree(y)+3)+1):
            if all(c*(12-r[i]) <= (8 if i==y else 11)+8*r[i]+sum(r[j] for j in h[i])
                   for i in h):
                census[c,len(D)] += 1
print("Rooted B types passing both codegree bounds and outsider two-walk bound:",
      sorted(census.items()), flush=True)
assert all(d==7 for c,d in census)

# Repeat the joint K4 slack-class test WITHOUT the old c<=2 filter.
# A witness omitting a column must contain all four disjoint slack
# vertices. Its Tutte groups, except for barrier vertices, use only
# u,v, their four slack vertices and B. Every neutral group uses B only.
V = range(24)
full = (1<<24)-1
O = tuple(range(4))
B = tuple(range(5,12))
BM = mask(B)
E = set(combinations(V,2))
keep = set(combinations(O,2)) | {(4,5)}
rootH = {(i,j) for i in range(5) for j in B if (i,j)!=(4,5)}

@cache
def parts(n,k,lo=1):
    if not k:
        return [()] if n==0 else []
    return [(a,)+q for a in range(lo,n+1,2) for q in parts(n-a,k-1,a)]

def forbidden_cuts(h):
    seen = set()
    for N in h:
        for sz in (5,7,9):
            for fs in combinations(bits(N),sz):
                F = mask(fs)
                if F in seen:
                    continue
                seen.add(F)
                cn = full
                for i in fs:
                    cn &= h[i]
                for cs in combinations(bits(cn),13-sz):
                    yield F,mask(cs)

def run(mult, xg):
    rr, pp = [], []
    row, s = 0,12
    for i,k in enumerate(mult):
        rr.append(tuple(range(row,row+k)))
        row += k
        if i==xg:
            pp.append((4,s))
            s += 1
        else:
            pp.append((s,s+1))
            s += 2
    H0 = rootH.copy()
    for R,P in zip(rr,pp):
        H0.update(edge(i,j) for i,j in product(R,P))
    for P,Q in combinations(pp,2):
        H0.update(edge(i,j) for i,j in product(P,Q))
    access = mask({4} | {j for P in pp for j in P})
    if max(s.bit_count() for s in adj(24,H0))>9:
        return {"base exceeds degree":1}, []
    if len(rr)==1:
        # F=B+the common slack pair, C=O. One accessible vertex of the
        # pair, followed by a PM on B-b, gives a near-PM on F.
        assert all(edge(i,j) in H0 for i,j in product(B+pp[0],O))
        return {"base has forbidden 9+4 cut":1}, []
    u,v = rr[0][0],rr[1][0]
    uv = edge(u,v)
    P,Q = pp[:2]
    pqm = mask(P+Q)
    tally = Counter()
    opened = []
    for t in range(6):
        for a in range(1,13-t,2):
            for b in range(1,13-t-a+1,2):
                for neutral in parts(12-t-a-b,t):
                    sizes = (a,b)+neutral
                    for nq,np in product(range(min(2,a-1)+1),range(min(2,b-1)+1)):
                        cols = (a-1-nq,b-1-np)+neutral
                        if sum(cols)>6:
                            continue
                        for qsub,psub in product(combinations(Q,nq),combinations(P,np)):
                            if nq==1 and 4 not in Q and qsub[0]!=Q[0]:
                                continue
                            if np==1 and 4 not in P and psub[0]!=P[0]:
                                continue
                            for yg in range(-1,len(sizes)):
                                if yg>=0 and not cols[yg]:
                                    continue
                                if yg>2 and neutral[yg-2]==neutral[yg-3]:
                                    continue
                                gps = [[u,*qsub],[v,*psub]]+[[] for _ in neutral]
                                ib = 6
                                for i,k in enumerate(cols):
                                    if i==yg:
                                        gps[i].append(5)
                                        k -= 1
                                    gps[i].extend(range(ib,ib+k))
                                    ib += k
                                H = H0.copy()
                                for A,C in combinations(gps,2):
                                    H.update(edge(i,j) for i,j in product(A,C) if edge(i,j)!=uv)
                                h = adj(24,H)
                                if H&keep or max(s.bit_count() for s in h)>9:
                                    continue
                                g = [full ^ s ^ (1<<i) for i,s in enumerate(h)]
                                p = matching(g)
                                if not all(p(BM ^ (1<<i)) for i in B):
                                    continue
                                partial_codeg = (h[4]&h[5]).bit_count()
                                tally["D full, degree legal"] += 1
                                if partial_codeg>2:
                                    tally["of these, forced root codegree >2"] += 1
                                nonbar = mask(i for A in gps for i in A)
                                must = nonbar | pqm
                                need = 12-must.bit_count()
                                if need<0:
                                    continue
                                halves = []
                                for more in combinations(bits(full ^ must),need):
                                    S = must|mask(more)
                                    if S & BM != BM and p(S) and p(full^S):
                                        assert p(S)==p(S ^ mask((u,v)))
                                        halves.append(S)
                                if not halves:
                                    continue
                                tally["positive templates"] += 1
                                tally["positive halves"] += len(halves)
                                fixed = adj(24,keep|{e for e in E-H if
                                          any(h[i].bit_count()==9 for i in e)})
                                pf = matching(fixed)
                                cuts = list(forbidden_cuts(h))
                                for S in halves:
                                    R = S ^ mask((u,v))
                                    def compulsory_pm(C):
                                        # A PM is required on R. If C is
                                        # isolated in G[R], it must match
                                        # in every completion retaining S.
                                        return ((C & R)==C and all(not (g[i] & (R^C))
                                                                    for i in bits(C)))
                                    for F,C in cuts:
                                        nf,nc = F.bit_count(),C.bit_count()
                                        # Both induced graphs have minimum
                                        # degree >=3. A 13-cut is impossible
                                        # if F near-matches and C matches.
                                        near = (nf<=7 or any(pf(F ^ (1<<i)) for i in bits(F))
                                                or (F & BM)==BM and bool(F & ~BM & access))
                                        perfect = nc<=6 or pf(C) or compulsory_pm(C)
                                        if near and perfect:
                                            tally["halves ruled out by 13-cut"] += 1
                                            break
                                    else:
                                        opened.append((gps,hex(S),partial_codeg))
    return dict(tally),opened

for mult in ((4,),(3,1),(2,2),(2,1,1),(1,1,1,1)):
    for xg in [-1]+[i for i in range(len(mult)) if i==0 or mult[i]!=mult[i-1]]:
        stats, opened = run(mult,xg)
        print("row multiplicities, x class:",mult,xg,stats,"open halves:",len(opened),
              "first:",opened[:1],flush=True)
```

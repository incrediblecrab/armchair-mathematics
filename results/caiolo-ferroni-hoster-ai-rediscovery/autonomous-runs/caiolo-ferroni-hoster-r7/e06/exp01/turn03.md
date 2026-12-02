```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import networkx as nx
import sympy as sp

def all_wheels(D=9):
    clock = monotonic()
    nmax = 4*D + 2
    # n=q-2 is the number of ordinary vertices on the path from rim
    # terminal L to rim terminal R. The hub is adjacent to all n.
    vertices = nmax + 3 + 2*D
    B = 4 + ((D+2)**2 * (4*comb(vertices,2))**D).bit_length()
    X = 1 << B
    ones = [(X**(h+1)-1)//(X-1) for h in range(D+2)]
    primes = iter(sp.primerange(2, 1000000))
    reps, buckets = {}, defaultdict(list)

    def adjtuple(G):
        nodes = sorted(G)
        return tuple(sum(1<<j for j,v in enumerate(nodes) if G.has_edge(u,v))
                     for u in nodes)

    @cache
    def sub(A, S):
        vs = [v for v in range(len(A)) if S>>v & 1]
        return tuple(sum(1<<j for j,w in enumerate(vs) if A[v]>>w & 1)
                     for v in vs)

    @cache
    def kind(A):
        if len(A) == 1:
            return 1
        G = nx.Graph()
        G.add_nodes_from(range(len(A)))
        G.add_edges_from((u,v) for u,nb in enumerate(A)
                         for v in range(u) if nb>>v & 1)
        if not nx.is_connected(G):
            return 0
        z = 1
        for C in nx.biconnected_components(G):
            if len(C) <= 2:
                continue
            H = G.subgraph(C)
            sig = tuple(sorted(d for _,d in H.degree()))
            for p,K in buckets[sig]:
                if nx.is_isomorphic(H,K):
                    break
            else:
                p = int(next(primes))
                reps[p] = adjtuple(H)
                buckets[sig].append((p,H.copy()))
            z *= p
        return z

    @cache
    def flatdist(A):
        if not A:
            return {(0,1):1}
        full = (1<<len(A))-1
        out = Counter()
        S = full
        while S:
            if S&1:
                z = kind(sub(A,S))
                if z:
                    k = S.bit_count()-1
                    for (h,w),c in flatdist(sub(A,full^S)).items():
                        out[k+h,z*w] += c
            S = (S-1)&full
        return dict(out)

    @cache
    def lower(k,z):
        if z == 1:
            return {(h,1):comb(k,h) for h in range(k+1)}
        if z in reps and len(reps[z]) == k+1:
            return flatdist(reps[z])
        p = next(p for p in reps if z%p==0)
        h = len(reps[p])-1
        out = Counter()
        for (i,u),c in lower(h,p).items():
            for (j,v),f in lower(k-h,z//p).items():
                out[i+j,u*v] += c*f
        return dict(out)

    @cache
    def aug(k,z):
        if not k:
            return 1
        return sum((-1)**(k-h+1)*c*ones[k-h]*aug(h,w)
                   for (h,w),c in lower(k,z).items() if h<k)

    # Terminal bits: H=1 (in A), R=2 (singleton), L=4 (in B).
    @cache
    def gtype(T,i,j,left,right,whole):
        G = nx.Graph()
        ts = [v for v in range(3) if T>>v&1]
        a = list(range(3,3+i))
        b = list(range(3+i,3+i+j))
        G.add_nodes_from(ts+a+b)
        G.add_edges_from((v,w) for v in a for w in b)
        G.add_edges_from((v,w) for v in a for w in ts if w in (1,2))
        G.add_edges_from((v,w) for v in b for w in ts if w in (0,1))
        offset = 3+i+j
        for length,endpoint in ((left,2),(right,1)):
            path = list(range(offset,offset+length))
            offset += length
            if not path:
                continue
            G.add_nodes_from(path)
            G.add_edges_from(zip(path,path[1:]))
            if 0 in ts:
                G.add_edges_from((0,v) for v in path)
            if endpoint in ts:
                G.add_edge(endpoint,path[0])
            if whole and 1 in ts:
                G.add_edge(1,path[-1])
        return kind(adjtuple(G))

    @cache
    def private(i,j):
        if not i or not j:
            return {(0,1):1} if i==j==0 else {}
        out = Counter()
        for a in range(1,i+1):
            for b in range(1,j+1):
                k = a+b-1
                if k>D:
                    continue
                z = gtype(0,a,b,0,0,False)
                m = comb(i-1,a-1)*comb(j,b)
                for (h,w),c in private(i-a,j-b).items():
                    if k+h<=D:
                        out[k+h,z*w] += m*c
        return dict(out)

    base = {(k,i,j,w):c for i in range(D+1) for j in range(D+1)
            for (k,w),c in private(i,j).items()}
    @cache
    def configurations(spec):
        if not spec:
            return base
        T,left,right,whole = spec[0]
        rest = configurations(spec[1:])
        out = Counter()
        fixed = T.bit_count()-1+left+right
        for i in range(D-fixed+1):
            for j in range(D-fixed-i+1):
                k = fixed+i+j
                z = gtype(T,i,j,left,right,whole)
                if z:
                    for (h,a,b,w),c in rest.items():
                        if k+h<=D:
                            out[k+h,i+a,j+b,z*w] += c*comb(i+a,i)*comb(j+b,j)
        return dict(out)

    # Strip maximal core-block runs from the two boundaries. What remains
    # consists of ordinary-only path blocks and nonadjacent hub-block runs.
    boundary, empty = defaultdict(Counter), defaultdict(Counter)
    for groups in ((7,), (1,6), (2,5), (3,4), (1,2,4)):
        H = next(T for T in groups if T&1)
        L = next(T for T in groups if T&4)
        R = next(T for T in groups if T&2)
        slack = D-(3-len(groups))
        for U in groups:
            for n in range(1,slack+1):
                spec = tuple((T,n if T==U else 0,0,T==U) for T in groups)
                empty[n].update(configurations(spec))
        for U in {0,H,L}:
            for V in {0,H,R}:
                allow = int(U!=0 and U!=H) + int(V!=0 and V!=H)
                for l in (range(1,slack+1) if U else [0]):
                    for r in (range(1,slack-l+1) if V else [0]):
                        spec = tuple((T,l if U==T else 0,r if V==T else 0,False)
                                     for T in groups)
                        dist = configurations(spec)
                        boundary[l+r,allow].update(dist)
                        if U and V and U!=V:
                            empty[l+r].update(dist)
    configurations.cache_clear()
    # Fan runs connect to the rest only at the hub.
    fans = [1]+[gtype(1,0,0,h,0,False) for h in range(1,D+1)]
    @cache
    def fanwords(h,m):
        if not m:
            return {1:1} if not h else {}
        out = Counter()
        for s in range(1,h-m+2):
            for w,c in fanwords(h-s,m-1).items():
                out[fans[s]*w] += c
        return dict(out)

    @cache
    def centres(e,allow):
        # For central length N and rank e there are v=N-e ordinary-only
        # blocks. Distribute their excess lengths, then insert the hub runs.
        rows = defaultdict(lambda: [0]*(nmax+1))
        for h in range(e+1):
            for m in range(h+1):
                for w,c in fanwords(h,m).items():
                    for N in range(max(1,e),nmax+1):
                        v = N-e
                        if v==0:
                            ways = int(m==1 and h==e and allow==2)
                        else:
                            ways = comb(v-1+allow,m)*comb(v+e-h-1,e-h)
                        rows[w][N] += c*ways
        return {w:[(n,c) for n,c in enumerate(row) if c] for w,row in rows.items()
                if any(row)}

    layers = [[defaultdict(int) for k in range(D+1)] for n in range(nmax+1)]
    for n,dist in empty.items():
        for (k,i,j,z),c in dist.items():
            layers[n][k][i,j] += c*aug(k,z)
    for (t,allow),dist in boundary.items():
        for e in range(D+1):
            for w,row in centres(e,allow).items():
                weighted = defaultdict(int)
                for (k,i,j,z),c in dist.items():
                    if k+e<=D:
                        weighted[k+e,i,j] += c*aug(k+e,z*w)
                for N,m in row:
                    if t+N<=nmax:
                        layer = layers[t+N]
                        for (k,i,j),c in weighted.items():
                            layer[k][i,j] += c*m
    print("assembled n=1..",nmax,"irreducible reps",len(reps),
          "elapsed",round(monotonic()-clock,2),flush=True)

    @cache
    def raw(n,r):
        d = r-1
        out = {}
        for i in range(d+1):
            for j in range(d+1):
                v = sum((-1)**(r-h+1)*ones[r-h-1]*layers[n][h].get((i,j),0)
                        for h in range(d+1))
                H = []
                for _ in range(d+1):
                    c = v%X
                    if 2*c>X:
                        c -= X
                    H.append(c)
                    v = (v-c)//X
                assert not v and H==H[::-1]
                g = []
                for l in range(d//2+1):
                    c = H[l]
                    g.append(c)
                    for h in range(d-2*l+1):
                        H[l+h] -= c*comb(d-2*l,h)
                assert not any(H)
                out[i,j] = tuple(g)
        return out

    def shifted(n,r,a,b):
        d = r-1
        out = defaultdict(lambda:[0]*(d//2+1))
        for (i,j),g in raw(n,r).items():
            for u in range(max(0,i-a),i+1):
                for v in range(max(0,j-b),j+1):
                    m = comb(a,i-u)*comb(b,j-v)
                    w = out[u,v]
                    for s,c in enumerate(g):
                        w[s] += c*m
        return out

    for (q,a,b,r),expected in [
        ((4,1,2,7),(142,7839,31915,8638)), ((4,1,3,7),(1257,68412,273714,72617)),
        ((4,3,1,7),(1361,74276,296547,78452)), ((6,1,1,7),(481,29291,124500,34479)),
        ((5,1,3,9),(1018,202801,2914988,6005805,1037217)),
        ((6,1,3,10),(2090,784161,19164512,75182105,43147920))]:
        if r-1<=D:
            actual = tuple(shifted(q-2,r,a,b)[0,0])
            assert actual==expected, ((q,a,b,r),actual,expected)

    pref = {5:[(1,4)],6:[(1,8)],7:[(1,32),(1,2)],8:[(1,64),(1,4)],
            9:[(1,64),(1,8),(1,1)],10:[(1,128),(1,8),(1,2)]}
    for r in range(3,D+2):
        d,s = r-1,(r-1)//2
        n0 = 2*d+1
        Q = []
        for n in range(1,n0):
            S = max(2,r-n-2)
            for a in range(1,S):
                Q.extend(tuple(g) for g in shifted(n,r,a,S-a).values() if any(g))
        finite = len(Q)
        rows = [shifted(n,r,1,1) for n in range(n0,n0+2*d+2)]
        order = 0
        for i in range(d+1):
            for j in range(d+1):
                gs = [tuple(row[i,j]) for row in rows]
                for h in range(2*d+1):
                    if any(gs[0]):
                        Q.append(gs[0])
                        order=max(order,h)
                    gs=[tuple(b-a for a,b in zip(u,v)) for u,v in zip(gs,gs[1:])]
                assert gs==[(0,)*(s+1)]
        def signmin(c,idx):
            a,b = c.numerator,c.denominator
            W = [(-a)**i*b**(s-i) for i in range(s+1)]
            return min((-1)**idx*sum(x*y for x,y in zip(g,W)) for g in Q)
        probes = [Fraction(a,b) for a,b in pref.get(r,[])]
        mv = [signmin(c,i) for i,c in enumerate(probes,1)]
        if len(probes)!=s-1 or not all(v>0 for v in mv):
            probes,mv = [],[]
            for e in range(-20,10):
                for j in range(32):
                    if len(probes)==s-1:
                        break
                    c=Fraction(2)**e*Fraction(32+j,32)
                    m=signmin(c,len(probes)+1)
                    if m>0:
                        probes.append(c)
                        mv.append(m)
                if len(probes)==s-1:
                    break
        cert = [min(g[0] for g in Q),*mv,min(g[-1] for g in Q)]
        print("r",r,"finite/infinite Q",(finite,len(Q)-finite),"q difference degree",order,
              "probes",list(map(str,probes)),"min",cert,
              "PASS" if min(cert)>0 and len(probes)==s-1 else "UNRESOLVED",
              "seconds",round(monotonic()-clock,2),flush=True)

all_wheels()
```

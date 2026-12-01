```python
from math import comb
from itertools import combinations
from functools import cache
from fractions import Fraction as Q
from collections import Counter

def single_line(n, k):
    l, r = n-k, n-3
    def rk(a, b):
        return a+b-3 + min(3, min(2, k-a) + l-b)
    flats = {}
    for a in range(k+1):
        for b in range(l+1):
            h = rk(a,b)
            if (a<k and rk(a+1,b)==h) or (b<l and rk(a,b+1)==h):
                continue
            if (a,b)==(0,0):
                flats[a,b] = (0,[1])
                continue
            diff = [0]*(h+2)
            top = (a,b)==(k,l)
            if top:
                H = [0]*(r+1)
            for (i,j),(u,F) in flats.items():
                if i>a or j>b:
                    continue
                gap = h-u
                w = (1 if gap%2 else -1)*comb(a,i)*comb(b,j)
                for t,z in enumerate(F):
                    v = w*z
                    diff[t] += v
                    diff[t+gap+1] -= v
                    if top:
                        H[t+gap] -= v
            F = []
            acc = 0
            for v in diff[:-1]:
                acc += v
                F.append(acc)
            assert F == F[::-1]
            flats[a,b] = (h,F)
            if top:
                H = [x+y for x,y in zip(H,F)]
    assert H.pop()==0 and H==H[::-1] and H[0]==comb(n-1,3)-comb(k,3)
    if k==2:
        # Independent uniform-matroid formula, Proposition 6.9.
        A, U = [1], [comb(n-1,r-1)] + [0]*(r-1)
        for j in range(r-1):
            w = comb(n,j)*comb(n-j-1,r-j-1)
            for i,z in enumerate(A):
                for v in range(1,r-j):
                    U[i+v] += w*z
            nxt = [0]*(j+1)
            for i,z in enumerate(A):
                nxt[i] += (i+1)*z
                if i<j:
                    nxt[i+1] += (j-i)*z
            A = nxt
        assert U==H
    work, g = H[:], []
    for j in range((r-1)//2+1):
        z = work[j]
        g.append(z)
        for i in range(r-2*j):
            work[i+j] -= z*comb(r-1-2*j,i)
    assert not any(work) and min(g)>0
    return tuple(g)

def catalog(s):
    pairs = list(combinations(range(s),2))
    edge = {p:1<<i for i,p in enumerate(pairs)}
    moves = [[] for _ in pairs]
    for b in range(2,s+1):
        for B in combinations(range(s),b):
            es = list(combinations(B,2))
            mask = sum(edge[p] for p in es)
            for k in ([b+1] if b==2 else [b,b+1]):
                digit = 16**(k-3)
                for p in es:
                    moves[edge[p].bit_length()-1].append((mask,digit))
    @cache
    def dp(free):
        if not free:
            return frozenset([0]),1
        e = free & -free
        hist,count = dp(free^e)
        hist = set(hist)
        for mask,digit in moves[e.bit_length()-1]:
            if free&mask==mask:
                rest,m = dp(free^mask)
                count += m
                hist.update(h+digit for h in rest)
        return frozenset(hist),count
    codes,count = dp((1<<len(pairs))-1)
    out = sorted(tuple((x//16**j)%16 for j in range(s-1)) for x in codes)
    dp.cache_clear()
    return out,count

cats = {}
for s in range(3,7):
    cats[s],p = catalog(s)
    print("outside",s,"histograms",len(cats[s]),"marked/unmarked packings on labelled outside points",p,flush=True)
assert cats[3]==[(0,0),(0,1),(1,0),(2,0),(3,0)]

def ev(g,y):
    # denominator^degree * G(-y); None denotes the positive leading coefficient.
    if y is None:
        return g[-1]
    a,b = -y.numerator,y.denominator
    v,p = g[-1],1
    for z in reversed(g[:-1]):
        p *= b
        v = a*v + p*z
    return v

def separators(gs):
    d = len(gs[0])-1
    for mesh in (1,4,16,64):
        runs = [(1,Q(1),Q(0))]
        for e in range(-32,13):
            unit = Q(2)**e
            for i in range(mesh):
                y = unit*Q(mesh+i,mesh)
                v0 = ev(gs[0],y)
                if not v0:
                    continue
                sign = 1 if v0>0 else -1
                vals = [sign*ev(g,y) for g in gs]
                if min(vals)<=0:
                    continue
                margin = min(Q(v,ev(g,-y)) for v,g in zip(vals,gs))
                if runs[-1][0]!=sign:
                    runs.append((sign,margin,y))
                elif margin>runs[-1][1]:
                    runs[-1] = (sign,margin,y)
        end = (-1)**d
        if runs[-1][0]!=end:
            runs.append((end,Q(1),None))
        else:
            runs[-1] = (end,Q(1),None)
        if len(runs)==d+1:
            return [q for _,_,q in runs]
    return None

def fallback(rows):
    import sympy as sp
    x = sp.Symbol("t")
    tally = Counter()
    for (s,h),g in rows.items():
        P = sp.Poly.from_list(list(g[::-1]),x,domain=sp.ZZ)
        S = P.sqf_part()
        neg = int(S.count_roots(-sp.oo,0))
        real = int(S.count_roots(-sp.oo,sp.oo))
        tally[S.degree(),neg,real] += 1
        if neg!=S.degree():
            print("CANDIDATE n,s,h,g,sqfree-degree,negative,real",n,s,h,g,S.degree(),neg,real,flush=True)
    print("Sturm tally",tally,flush=True)

worst = (Q(1),None)
totalchecks = 0
for n in range(17,25):
    ks = sorted(set(range(2,8)) | {n-s for s in cats})
    G = {k:single_line(n,k) for k in ks}
    D = {k:tuple(v-u for v,u in zip(G[k],G[2])) for k in range(3,8)}
    rows = {}
    for s,hs in cats.items():
        L = n-s
        for h in hs:
            g = tuple(z+sum(b*D[j+3][i] for j,b in enumerate(h)) for i,z in enumerate(G[L]))
            assert min(g)>0
            rows[s,h] = g
    cuts = separators(list(set(rows.values())))
    groups = [(rows,cuts)] if cuts else []
    if not cuts:
        for s in cats:
            rr = {key:g for key,g in rows.items() if key[0]==s}
            groups.append((rr,separators(list(set(rr.values())))))
    for rr,cut in groups:
        if not cut:
            fallback(rr)
            continue
        assert cut[0]==0 and cut[-1] is None
        assert all(a<b for a,b in zip(cut[:-2],cut[1:-1]))
        local = (Q(1),None)
        for (s,h),g in rr.items():
            for j,y in enumerate(cut):
                sign = (-1)**j if y is not None else 1
                v = sign*ev(g,y)
                assert v>0
                totalchecks += 1
                frac = Q(v,sign*ev(G[n-s],y))
                if frac<local[0]:
                    local = frac,(n,s,h,str(y))
        if local[0]<worst[0]:
            worst = local
        print("n",n,"s",sorted({s for s,h in rr}),"distinct G",len(set(rr.values())),
              "interior |cuts|",','.join(str(y) for y in cut[1:-1]),
              "min(g0),min(gd)",min(g[0] for g in rr.values()),min(g[-1] for g in rr.values()),
              "least retained fraction",str(local[0]),"at",local[1],flush=True)
    if n==17:
        print("n=17,s=3,three extra triples: ascending gamma",rows[3,(3,0)],flush=True)
print("strict sign checks including endpoints",totalchecks,"global least retained fraction",str(worst[0]),"at",worst[1])
```

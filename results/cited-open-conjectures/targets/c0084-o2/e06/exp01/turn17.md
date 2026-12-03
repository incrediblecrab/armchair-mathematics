```python
from collections import Counter
from functools import lru_cache
import time

def mv(M, p):
    a,b,c,d = M
    x,y = p
    return a*x+b*y,c*x+d*y

def mm(M,N):
    a,b,c,d = M
    e,f,g,h = N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def neg(p):
    return tuple(-a for a in p)

Id = (1,0,0,1)
S = ((1,0,-3,-1),(-1,0,3,1),(1,1,0,-1))
F = [Id]
for m in F:
    for s in S[1:]:
        v = mm(m,s)
        if v not in F: F.append(v)
inv = [next(v for v in F if mm(v,u)==Id) for u in F]
mr = [[F.index(mm(f,s)) for f in F] for s in S]
D = [mv(f,(0,1)) for f in F]
H = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
H += tuple(map(neg,H))
A = (2,3,2,2,3,3)*2
B = (1,2,1,1,2,2)*2
C = {mv(f,p) for f in F for p in ((2,-3),(-1,2))}
ref = []
for a,b in H[:6]:
    cand = [(u,v,(1-u*a,-u*b,-v*a,1-v*b)) for u,v in C if a*u+b*v==2]
    (u,v,r), = [q for q in cand if q[2] in F]
    ref.append((a,b,u,v,[F.index(mm(r,f)) for f in F]))

def step(w,i):
    a,b,f = w
    c,d = D[f] if i==0 else (0,0)
    return a+c,b+d,mr[i][f]

def bits(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m -= b

def invert_pair(g,f):
    return F.index(mm(neg(inv[f]),F[g])),F.index(inv[f])

pairs = [(g,f) for g in range(12) for f in range(12) if (g,f)<=invert_pair(g,f)]
classes = ((0,3),(3,0),(1,3),(2,3),(3,1),(3,2))
indexes = {}
for nm in classes:
    n,m = nm
    delta = (int(n==3),int(m==3))
    def key(g,f):
        return mv(F[g],nm),mv(F[g],delta),f
    lookup = {}
    count = 0
    for g,f in pairs:
        k,k1 = key(g,f),key(*invert_pair(g,f))
        if k not in lookup:
            assert k1 not in lookup
            lookup[k] = lookup[k1] = count
            count += 1
        else: assert lookup[k]==lookup[k1]
    indexes[nm] = lookup
expected = {(cl,j) for cl,jj in (
    ((0,3),(0,10,40)),
    ((3,0),(0,9,12,13,14,16,18,22,23,24,30,31,36,38,39,40)),
    ((3,1),(4,6,8,10,12,15,22,46,54,70,74)),
) for j in jj}

def audit(N):
    start = time.monotonic()
    E = (0,0,0)
    G = [E]; ids = {E:0}; L = [0]; parents = [(0,0)]
    for j,w in enumerate(G):
        if L[j]==N: break
        for i in range(3):
            y = step(w,i)
            if y not in ids:
                ids[y] = len(G); G.append(y); L.append(L[j]+1); parents.append((j,i))
    mult = [[ids.get(step(w,i),-1) for w in G] for i in range(3)]
    ideal = [1]; down = [[]]; up = [0]*len(G)
    for j in range(1,len(G)):
        h,i = parents[j]
        dn = [h]+[mult[i][k] for k in down[h]]
        assert min(dn)>=0 and len(set(dn))==L[j]
        down.append(dn); bit = 1<<j; J = bit
        for k in dn:
            up[k] |= bit
            if L[k]+1==L[j]: J |= ideal[k]
        ideal.append(J)
    # Independent orientation check: crossed integer hyperplanes from the
    # fundamental alcove to w(1/7,1/7), not using a length comparison.
    for j,(p,q,h) in enumerate(G):
        c,d = mv(F[h],(1,1))
        lower = set()
        for a,b,u,v,target in ref:
            s = a*p+b*q
            fl = s+(a*c+b*d)//7
            for k in (range(1,fl+1) if fl>=0 else range(fl+1,1)):
                lower.add(ids[p+(k-s)*u,q+(k-s)*v,target[h]])
        assert lower==set(down[j]),G[j]
    scores = [tuple(a*p+b*q for a,b in H) for p,q,h in G]
    hmask = [0]*12
    for j,w in enumerate(G): hmask[w[2]] |= 1<<j
    tests = []
    for h in range(12):
        vals = [row[h] for row in scores]
        low,high = min(vals),max(vals)
        arr = [0]*(high-low+1)
        for j,v in enumerate(vals): arr[v-low] |= 1<<j
        for k in range(1,len(arr)): arr[k] |= arr[k-1]
        tests.append((low,arr))
    @lru_cache(None)
    def base(j):
        rows = [None]*12
        for i in bits(ideal[j]):
            h = G[i][2]
            rows[h] = scores[i] if rows[h] is None else tuple(map(max,rows[h],scores[i]))
        return rows
    @lru_cache(None)
    def chamber(p,q):
        return next((g,n,m) for g,v in enumerate(inv) if min((nm:=mv(v,(p,q))))>=0 for n,m in (nm,))
    covered=set(); observed=set(); hist=Counter(); active_tops=Counter()
    npairs=nzero=nontrivial=fail=0
    for j,(p,q,f) in enumerate(G):
        g,n,m = chamber(p,q)
        n0,m0 = min(3,n),min(3,m)
        anchor = mv(F[g],(n0,m0))
        extrap = [(n-n0)*a+(m-m0)*b for a,b in zip(A,B)]
        polygon = 0
        for h,R in enumerate(base(ids[*anchor,f])):
            if R is None: continue
            row = hmask[h]
            for (bound,extra,(low,arr)) in zip(R,extrap,tests):
                k = bound+extra-low
                row &= 0 if k<0 else arr[min(k,len(arr)-1)]
            polygon |= row
        J=ideal[j]
        assert polygon==J,G[j]
        tag=None
        if n0==m0==3:
            pair=min((g,f),invert_pair(g,f))
            tag=((3,3),pairs.index(pair))
        elif n0==3 or m0==3:
            nm=(n0,m0)
            delta=(int(n0==3),int(m0==3))
            tag=(nm,indexes[nm][anchor,mv(F[g],delta),f])
        if tag is not None: covered.add(tag)
        P=Q=0
        for i in bits(J):
            v=L[i]+(up[i]&J).bit_count()-L[j]
            assert v>=0
            if v:
                P |= 1<<i
                Q |= ideal[i]
        npairs+=J.bit_count(); nzero+=J.bit_count()-P.bit_count()
        sources = Q&~P
        if sources:
            if tag is not None: observed.add(tag)
            active_tops[(n0,m0)]+=1
        nontrivial+=sources.bit_count()
        for i in bits(sources):
            k=(P&up[i]).bit_count()
            hist[k]+=1
            if k==0: fail+=1
    print("bound, tops, all ordered pairs compared for polygon membership, directed down-edges compared:",
          N,len(G),len(G)**2,sum(L))
    print("comparable pairs, zeros, zeros below positives, lookup failures:",npairs,nzero,nontrivial,fail)
    print("detector multiplicities:",sorted(hist.items()))
    print("unbounded templates sampled, active templates predicted, active templates seen:",
          len(covered),len(expected),len(observed))
    print("unexpected active templates:",sorted(observed-expected),"predicted active but not seen:",sorted(expected-observed))
    print("active tops by capped dominant coordinate:",sorted(active_tops.items()))
    print("elapsed seconds",round(time.monotonic()-start,1))
    assert len(covered)==474 and not(observed-expected) and fail==0
audit(80)
```

```python
# Standalone replay. Default: verify all scalar bounds and replay the two
# priority instances. TRACE15_RANGE=lo:hi instead replays that slice of the
# 746 residual pairs, ordered by (q,p). Small slices fit the 300-second limit.
# TRACE15_CERT=path.gz writes actual weighted bins, not just their hashes.
import gzip
import json
import os
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import sha256
from math import comb, factorial
from struct import pack as binary
from time import monotonic
import numpy as np

start = monotonic()
J = range(16)
pm = [(1 << j)-1 for j in J]
ab = [(a,b) for a in range(7) for b in range(7-a)]
pc = np.array([s.bit_count() for s in range(32768)], dtype=np.int8)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

@cache
def K(n,t):
    if t == 0:
        return 1 << n
    r = (n-t)//2
    return (1 << (n-t-2*r))*L(t+2*r,r)

def splits(p,q):
    return [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]

def layer_weights(p,q):
    return [C(p,a)*C(q,b) for a,b in ab]

def mask(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v

def first(x):
    return (x & -x).bit_length()-1

def rankcap(k,t):
    if t <= 0:
        return C(15,k)
    if t > k:
        return 0
    return max(sum(C(t+2*r,i)*C(15-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range((15-t)//2+1))

rc = [[rankcap(k,max(2*a,2*k-15+2*b)) for k in J] for a,b in ab]
H = [min(K(15,2*(a+b)), K(15,2*a)*K(15,2*b)//32768, sum(v))
     for (a,b),v in zip(ab,rc)]

@cache
def left(p,r):
    n = p+2*r
    return L(n,r), [(C(n,i),C(n-1,i-1)) for i in range(r+1)]

@cache
def right(q,r):
    k = 8-r
    n = q+15-2*r
    return L(n,k-1), C(n,k), C(n-1,k-1)

def single(p,q,r):
    z,levels = left(p,r)
    base,shell,star = right(q,r)
    return z*base + sum(max(x*star,y*shell) for x,y in levels)

coeff = [sum(h*factorial(7-a)//factorial(b) for (a,b),h in zip(ab,H)
             if 7-a-b == j) for j in range(1,8)]
def ratio(x):
    return sum(Fraction(c,x**j) for j,c in enumerate(coeff,1))
assert ratio(746) > 1 >= ratio(747)

small = []
ntop = nbridge = nfinite = 0
for q in range(2,753):
    vq = [sum(h*C(q,b) for (aa,b),h in zip(ab,H) if aa == a)
          for a in range(7)]
    for p in range(2,q+1):
        B = max(splits(p,q))
        upper = sum(C(p,a)*v for a,v in enumerate(vq))
        if q >= 729:
            assert 2*upper <= B
            nbridge += 1
            continue
        nfinite += 1
        if upper > B:
            small.append((p,q))
        for r in range(max(0,7-q),min(7,p)+1):
            assert single(p,q,r) <= B and single(q,p,7-r) <= B
            ntop += 2
assert (nfinite,ntop,len(small),nbridge) == (264628,4212214,7448,17748)
print("SCALAR CERTIFICATE",nfinite,"finite pairs;",ntop,"single-top bounds;",
      len(small),"zero-top residuals;",nbridge,"bridge pairs; R(747) =",ratio(747),
      flush=True)

V = []
for s in range(32768):
    h = max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
    for a,b in ab:
        if h >= max(2*a,2*(s.bit_count()+b)-15):
            V.append((a,s,b))

class Graph:
    def __init__(self,V):
        a,s,b = np.array(V,dtype=np.int32).T
        k = pc[s]
        f,g = [],[]
        for j,m in enumerate(pm):
            c = pc[s&m]
            f.append([mask(c-a >= h) for h in range(23)])
            g.append([mask(15-j-k+c-b >= h) for h in range(23)])
        self.data = []
        for a,s,b in V:
            z = [(j,(s&m).bit_count()) for j,m in enumerate(pm)
                 if j in (0,15) or ((s>>(j-1))&3) == 1]
            self.data.append(([f[j][j-c+a] for j,c in z],
                              [g[j][s.bit_count()-c+b] for j,c in z]))
    def row(self,i):
        us,vs = self.data[i]
        x = y = 0
        for z in us:
            x |= z
        for z in vs:
            y |= z
        return x & y

G = Graph(V)
a,s,b = np.array(V,dtype=np.int32).T
lm = [mask((a==x)&(b==y)) for x,y in ab]
km = [mask(pc[s]==k) for k in J]

def caps(D):
    out = []
    for i,m in enumerate(lm):
        E = D&m
        n = E.bit_count()
        if n > H[i]//2:
            n = sum(min(c,(E&z).bit_count()) for c,z in zip(rc[i],km) if c)
        out.append(min(n,H[i]))
    return out

w = np.array([layer_weights(*z) for z in small],dtype=np.int64)
Bv = np.array([max(splits(*z)) for z in small],dtype=np.int64)
assert max(sum(map(int,x)) for x in w)*max(H) < 2**63
bad = np.zeros(len(small),bool)
D = (1<<len(V))-1
tier_hash = sha256()
def tier(i,E):
    v = caps(E)
    tier_hash.update((",".join(map(str,[i]+v))+"\n").encode())
    fail = w@v > Bv
    if i != -1:
        fail &= w[:,ab.index((V[i][0],V[i][2]))] > 0
    return fail

for degree in (6,5):
    seq = sorted(np.flatnonzero(a+b==degree).tolist(),
                 key=lambda i:((D&G.row(i)).bit_count(),i))
    for i in seq:
        bad |= tier(i,D&G.row(i))
        D ^= 1<<i
bad |= tier(-1,D)
core = [z for z,f in zip(small,bad) if f]
assert len(core) == 746
assert tier_hash.hexdigest() == "5a205634dafe9631ee10bde6a6fde1f13a584be9db5917b69cce918b353e22a3"
print("TIER CERTIFICATE",len(small)-len(core),"additional pairs;",
      "coefficient stream",tier_hash.hexdigest(),flush=True)

def planted(u,r):
    a,s,b = u
    return (s&pm[2*r]).bit_count() >= a+r and (s>>(2*r+1)).bit_count()+b <= 7-r

bucket = {}
reps,counts,mem = [],[],[]
for i,u in enumerate(V):
    n = G.row(i)
    assert (n>>i)&1
    key = hash(n)
    for g in bucket.get(key,()):
        if G.row(reps[g]) == n:
            break
    else:
        g = len(reps)
        reps.append(i)
        bucket.setdefault(key,[]).append(g)
        counts.append([0]*28)
        mem.append(0)
    counts[g][ab.index((u[0],u[2]))] += 1
    mem[g] |= sum(1<<r for r in range(8) if planted(u,r))
del G,bucket
U = [V[i] for i in reps]
N = len(U)
assert (len(V),N) == (125192,79593)
counts = np.array(counts,dtype=np.int32)
G = Graph(U)
full = (1<<N)-1
anchors = [mask([(m>>r)&1 for m in mem]) for r in range(8)]

# Independent prefix test: each byte contains one prefix, from 0 to 15.
# Every byte of HIGH + counts - omissions - threshold lies in [0,255],
# so there can be no inter-byte carry or borrow.
ones = sum(1<<(8*j) for j in J)
high = 128*ones
profile = []
for a,s,b in U:
    c = [(s&m).bit_count() for m in pm]
    profile.append((a,s.bit_count()+b,int.from_bytes(bytes(c),"little"),
                    int.from_bytes(bytes(j-x for j,x in enumerate(c)),"little")))
def passes(i,j):
    a,kb,_,miss = profile[i]
    t,lb,c,_ = profile[j]
    return bool((high+c-miss-ones*max(a+t,kb+lb-15)) & high)
assert all(passes(i,i) for i in range(N))

# These four fixed pivots replace search in the 21 hard root cases.
hard = {(i,i) for i in range(2,10)} | {
    (2,3),(3,5),(3,8),(4,7),(5,9),(6,10),(7,12),
    (2,5),(2,6),(2,11),(3,9),(4,12),(5,15)}
pivots = {(0,1):(1,3239,0), (1,2):(1,2845,0),
          (2,3):(0,2693,0), (3,4):(0,11219,0)}

@cache
def children(rs):
    i = U.index(pivots[rs])
    plus = G.row(i)
    # This is the same sufficient dominance criterion used in Turn 8.
    a,s,b = U[i]
    cs = [(s&m).bit_count() for m in pm]
    aa,ss,bb = np.array(U,dtype=np.int32).T
    ok = np.ones(N,bool)
    for j,m in enumerate(pm):
        c = pc[ss&m]
        ok &= (c-aa <= cs[j]-a) & (c-pc[ss]-bb <= cs[j]-s.bit_count()-b)
    dominated = mask(ok)
    for j in bits(dominated):
        assert not G.row(j)&~plus
    return plus,full^dominated

output = os.getenv("TRACE15_CERT")
cert = gzip.open(output,"xt",compresslevel=2) if output else None
def emit(obj):
    if cert is not None:
        cert.write(json.dumps(obj,separators=(",",":"))+"\n")

def cover(D,r,rival,p,q,tag,W):
    A = D&anchors[r]
    O = D&~A
    ax = set(bits(A))
    bx = set(bits(D&anchors[rival])) if rival is not None else set()
    def key(i):
        inside = i in ax
        return (inside,((O if inside else A)&~G.row(i)).bit_count(),
                i not in bx,-mem[i].bit_count(),U[i],i)
    order = sorted(bits(D),key=key)
    n = len(order)
    local = Graph([U[i] for i in order])
    cut = n-len(ax)
    anchor = ((1<<n)-1)^((1<<cut)-1)
    row = lru_cache(maxsize=384)(local.row)
    # Verify the planted lower bound on the same induced graph.
    assert all(not anchor&~row(j) for j in range(cut,n))
    demand = [int(W[i]) for i in order]
    lb = sum(demand[cut:])
    active = mask([x>0 for x in demand])
    ub = classes = checks = 0
    digest = sha256()
    emit(["leaf",p,q,tag,r,rival])
    while active:
        i = first(active)
        cl = [i]
        available = active & ~row(i)
        preferred = available & anchor
        if preferred:
            j = first(preferred)
            cl.append(j)
            available &= ~row(j)
        while available:
            j = first(available)
            cl.append(j)
            available &= ~row(j)
        mult = min(demand[i] for i in cl)
        assert mult > 0
        ids = [order[i] for i in cl]
        for t,i in enumerate(ids):
            for j in ids[:t]:
                assert not passes(i,j)
                checks += 1
        for i in cl:
            demand[i] -= mult
            if demand[i] == 0:
                active ^= 1<<i
        ub += mult
        classes += 1
        digest.update(binary("<QI",mult,len(ids)))
        digest.update(binary("<"+"I"*len(ids),*ids))
        if cert is not None:
            emit([mult,*ids])
    assert not any(demand) and lb <= ub <= max(splits(p,q))
    row.cache_clear()
    emit(["end",lb,ub,classes,checks,digest.hexdigest()])
    print("REPLAY",p,q,tag,"anchor",r,"interval",(lb,ub),"B",max(splits(p,q)),
          "bins",classes,"direct pair checks",checks,"bin SHA256",digest.hexdigest(),
          flush=True)
    return lb,ub

try:
    emit(["trace15-v1","type order: middle bitmap, then lexicographic (a,b)",
          "class ID: first occurrence of identical closed raw neighborhood",H])
    selection = os.getenv("TRACE15_RANGE")
    if selection:
        lo,hi = map(int,selection.split(":"))
        assert 0 <= lo < hi <= len(core)
        cases = core[lo:hi]
    else:
        cases = [(2,2),(3,4)]
    for p,q in cases:
        sp = splits(p,q)
        W = counts@np.array(layer_weights(p,q),dtype=np.int64)
        if (p,q) not in hard:
            cover(full,sp.index(max(sp)),None,p,q,"root",W)
        else:
            rs = tuple(sorted(sorted(range(8),key=lambda r:(-sp[r],r))[:2]))
            for tag,D in zip(("+","-"),children(rs)):
                vals = [sum(int(W[i]) for i in bits(D&A)) for A in anchors]
                r = vals.index(max(vals))
                rival = rs[0] if r != rs[0] else rs[1]
                cover(D,r,rival,p,q,tag,W)
    print("REPLAY COMPLETE",len(cases),"pairs; certificate output",
          output if output else "deterministic generation, no file requested",
          "seconds",round(monotonic()-start,1),flush=True)
finally:
    if cert is not None:
        cert.close()
```

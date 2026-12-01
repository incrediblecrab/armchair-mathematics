```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd
import numpy as np
import sympy as sp

# All F_2^5 supports, with one distinguished nonzero column allowed
# multiplicity 0..8 and all 30 other multiplicities independently 0 or 1.
K = 8
E = 16
ALL = (1 << 15)-1
gens = [tuple(x ^ ((((x>>i) ^ (x>>(i+1))) & 1)*(3<<i))
              for x in range(16)) for i in range(3)]
gens.append(tuple(x ^ ((x&1)<<1) for x in range(16)))
elts = [tuple(range(16))]
seen = set(elts)
for p in elts:
    for s in gens:
        y = tuple(s[v] for v in p)
        if y not in seen:
            elts.append(y)
            seen.add(y)
gp = np.array(elts,dtype=np.int16)
G = np.arange(len(gp),dtype=np.int32)
basis = [1,2,4,8]
pw4 = np.array([1,16,256,4096],dtype=np.int32)
lookup = np.full(65536,-1,dtype=np.int32)
lookup[gp[:,basis]@pw4] = G
inv = lookup[np.argsort(gp,axis=1)[:,basis]@pw4]
assert len(G)==20160 and min(inv)>=0

def chunk(start,n):
    t = np.zeros((1<<n,len(gp)),dtype=np.uint16)
    for i in range(n):
        k = 1<<i
        bit = np.left_shift(np.uint32(1),gp[:,start+i].astype(np.uint32)-1)
        t[k:2*k] = t[:k] | bit.astype(np.uint16)
    return t

lo,hi = chunk(1,8),chunk(9,7)
def act(p,s):
    return lo[s&255,p] | hi[s>>8,p]

def subsets(s):
    x = s
    while True:
        yield x
        if not x:
            return
        x = (x-1)&s

def bits(s):
    while s:
        b = s&-s
        yield b
        s -= b

forms4 = [sum(1<<(v-1) for v in range(1,16) if (u&v).bit_count()%2)
          for u in (1,2,4,8)]

@lru_cache(None)
def pivots(U):
    rows = {}
    for w in forms4:
        w &= U
        while w:
            bit = 1<<(w.bit_length()-1)
            if bit not in rows:
                rows[bit] = w
                break
            w ^= rows[bit]
    return tuple(sorted(rows.items(),reverse=True))

# Modulo e=16 each nonzero quotient direction has two possible lifts.
# D records directions with both, U with exactly one, and A subset U
# records those singletons having their e-coordinate set. Shears add
# a restricted linear form to A. GL(4,2) acts on all three masks.
dmap = {}
umaps,pairs,reps,weights = [],[],[],[]
for D in range(1<<15):
    if D in dmap:
        continue
    yd = act(G,D)
    im,ix = np.unique(yd,return_index=True)
    di = len(umaps)
    for v,p in zip(im,inv[ix]):
        dmap[int(v)] = (di,int(p))
    dmap[D] = (di,0)
    GD = G[yd==D]
    um = {}
    umaps.append(um)
    for U in subsets(ALL^D):
        if U in um:
            continue
        yu = act(GD,U)
        im,ix = np.unique(yu,return_index=True)
        ui = len(pairs)
        for v,p in zip(im,inv[GD[ix]]):
            um[int(v)] = (ui,int(p))
        um[U] = (ui,0)
        GU = GD[yu==U]
        rows = pivots(U)
        signs = {}
        pairs.append((rows,signs))
        for A in subsets(U ^ sum(b for b,_ in rows)):
            if A in signs:
                continue
            ya = act(GU,A)
            for bit,row in rows:
                ya = np.where((ya&bit)!=0,ya^row,ya)
            ims = np.unique(ya)
            h = len(reps)
            for v in ims:
                signs[int(v)] = h
            reps.append((D,U,A))
            weights.append((20160//len(GU))*len(ims)*(1<<len(rows)))

def classify(D,U,A):
    di,p = dmap[D]
    if p:
        U,A = int(act(p,U)),int(act(p,A))
    ui,p = umaps[di][U]
    if p:
        A = int(act(p,A))
    rows,signs = pairs[ui]
    for bit,row in rows:
        if A&bit:
            A ^= row
    return signs[A]

layers = [[] for _ in range(31)]
children,r0,r1,columns,shortwords = [],[],[],[],[]
forms5 = [sum(1<<(v-1) for v in range(1,32) if (u&v).bit_count()%2)
          for u in range(1,32)]
mark = 1<<(E-1)
for h,(D,U,A) in enumerate(reps):
    assert classify(D,U,A)==h
    n = 2*D.bit_count()+U.bit_count()
    layers[n].append(h)
    ch = Counter()
    for bit in bits(U):
        ch[classify(D,U^bit,A&~bit)] += 1
    for bit in bits(D):
        for a in (A,A|bit):
            ch[classify(D^bit,U|bit,a)] += 1
    children.append(tuple(ch.items()))
    assert sum(ch.values())==n
    x = D | (U^A) | ((D|A)<<16)
    columns.append(x)
    w0 = {0} | {w&x for w in forms5}
    w1 = {0} | {w&(x|mark) for w in forms5}
    r0.append(len(w0).bit_length()-1)
    r1.append(len(w1).bit_length()-1)
    cs = [w for w in w1 if w and (w&~mark).bit_count()<=4
          and not any(z and z!=w and z&w==z for z in w1)]
    shortwords.append([(w,(w&~mark).bit_count(),int(bool(w&mark))) for w in cs])
assert all(sum(weights[i] for i in L)==comb(30,n) for n,L in enumerate(layers))
print("Point-stabilizer orbits by unmarked support size:",list(map(len,layers)),
      "total",len(reps),flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

@lru_cache(None)
def sturm(g):
    a = prim(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(prim([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            k = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for i,v in enumerate(b):
                a[k+i] -= c*v
            a = prim(a)
        if not a:
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-v for v in a])
    def variations(xs):
        signs = [z>0 for z in xs if z]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return len(seq[0])-1,variations((-1)**(len(p)-1)*p[-1] for p in seq),variations(p[0] for p in seq)

N = 30+K
w = 2*N + factorial(N).bit_length()+3
B = 1<<w
mask,half = B-1,B//2
pw = [1<<(w*j) for j in range(N+1)]
def reverse(z,r):
    a = 0
    for _ in range(r+1):
        v = ((z+half)&mask)-half
        a = (a<<w)+v
        z = (z-v)>>w
    assert z==0
    return a

def gamma(h,r):
    hh = [(h>>(w*i))&mask for i in range(r)]
    assert h>>(w*r)==0 and hh==hh[::-1] and hh[0]>0
    g = []
    for j in range((r-1)//2+1):
        g.append(hh[j]-sum(v*comb(r-1-2*k,j-k) for k,v in enumerate(g)))
    assert min(g)>=0
    while not g[-1]:
        g.pop()
    return tuple(g)

def run():
    prev = {(layers[0][0],0):([0],[1])}
    stats,exception,inter,lab = Counter(),Counter(),Counter(),Counter()
    distinct = set()
    for n in range(1,N+1):
        now = {}
        for m in range(max(0,n-30),min(n,K)+1):
            ranks = r1 if m else r0
            for h in layers[n-m]:
                rank = ranks[h]
                r = n-rank
                ch = [((j,m),count) for j,count in children[h]]
                cyclic = all(ranks[j]==rank for j,_ in children[h])
                if m:
                    ch.append(((h,m-1),m))
                    cyclic &= m!=1 or r0[h]==rank
                A,I = [0]*n,[0]*(min(n,5)+1)
                for key,count in ch:
                    src,ind = prev[key]
                    if count==1:
                        A = [x+y for x,y in zip(A,src)]
                    else:
                        A = [x+count*y for x,y in zip(A,src)]
                    for j,v in enumerate(ind):
                        I[j] += count*v
                for j in range(1,n):
                    A[j],rem = divmod(A[j],n-j)
                    assert rem==0
                for j in range(len(I)):
                    if j<n:
                        I[j],rem = divmod(I[j],n-j)
                        assert rem==0
                    else:
                        I[j] = int(n==rank)
                f = 0
                if cyclic:
                    # f=(-1)^r H; A[j] sums f over all proper j-subsets
                    # (noncyclic and empty subsets contribute zero here).
                    P = sum(A)
                    f,rem = divmod(1-pw[r]+P-reverse(P,r),B-1)
                    assert rem==0
                    g = gamma((-1)**r*f,r)
                    assert g[0]==sum((-1)**(rank-j)*v for j,v in enumerate(I) if v)
                    if rank==5 and r>=9 and m>=2:
                        d,vm,v0 = sturm(g)
                        stats[m] += 1
                        lab[m] += 31*weights[h]
                        distinct.add((r,g))
                        if (len(g)-1,d,vm,v0)!=((r-1)//2,)*3+(0,):
                            exception[r,len(g)-1,d,vm,v0] += 1
                        if vm-v0!=d:
                            print("DEFICIT: multiplicity",m,"on column",E,
                                  "one on",[b.bit_length() for b in bits(columns[h])],
                                  "rank",r,"gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
                            return
                        cs = [a for a,z,y in shortwords[h] if 3<=z+y*m<=4]
                        inter[m] += any(u&v for j,u in enumerate(cs) for v in cs[:j])
                    if n-m==30 and m in (1,K):
                        print("All 30 unmarked directions present, marked multiplicity",m,
                              "rank",r,"gamma ascending",g,"Sturm",sturm(g),flush=True)
                now[h,m] = (A+[f],I)
        prev = now
        if n in (15,23,30):
            print("Finished total size",n,"tested so far",sum(stats.values()),flush=True)
    print("Full-rank cyclic states with dual rank >=9; multiplicity, GL(5,2) orbits,"
          " labelled vectors (all 31 choices of repeated direction), intersecting short circuit orbits:")
    print([(m,stats[m],lab[m],inter[m]) for m in range(2,K+1)])
    print("Distinct (rank,gamma)",len(distinct),"departures from maximal square-free degree and (d,0):",
          dict(exception))

run()
```

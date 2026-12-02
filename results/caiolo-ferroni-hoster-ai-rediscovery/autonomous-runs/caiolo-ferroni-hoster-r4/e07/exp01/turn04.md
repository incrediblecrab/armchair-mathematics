```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd
import numpy as np
import sympy as sp

# All multiplicity vectors on F_2^4 \ {0} with total multiplicity <= 19,
# modulo GL(4,2). No per-direction cap and no prescribed support.
N = 19
gens = [tuple(x ^ ((((x >> i) ^ (x >> (i+1))) & 1) * (3 << i))
              for x in range(16)) for i in range(3)]
gens.append(tuple(x ^ ((x & 1) << 1) for x in range(16)))
elts = [tuple(range(16))]
seen = set(elts)
for p in elts:
    for s in gens:
        y = tuple(s[v] for v in p)
        if y not in seen:
            elts.append(y)
            seen.add(y)
assert len(elts) == 20160
gp = np.array(elts, dtype=np.int16)
basis = [1,2,4,8]
powers = np.array([1,16,256,4096], dtype=np.int32)
lookup = np.full(65536,-1,dtype=np.int32)
lookup[gp[:,basis] @ powers] = np.arange(len(gp))
inv = lookup[np.argsort(gp,axis=1)[:,basis] @ powers]

def chunk(start,n):
    t = np.zeros((1 << n,len(gp)),dtype=np.uint16)
    for i in range(n):
        k = 1 << i
        bit = np.left_shift(np.uint32(1),gp[:,start+i].astype(np.uint32)-1)
        t[k:2*k] = t[:k] | bit.astype(np.uint16)
    return t

lo,hi = chunk(1,8),chunk(9,7)

@lru_cache(maxsize=131072)
def image(p,x):
    return int(lo[x&255,p] | hi[x>>8,p])

@lru_cache(maxsize=65536)
def compose(p,q):
    return int(lookup[gp[p,gp[q,basis]] @ powers])

groups = [np.arange(len(gp),dtype=np.int32)]
groupid = {groups[0].tobytes():0}
def intern(a):
    key = a.tobytes()
    i = groupid.get(key)
    if i is None:
        i = groupid[key] = len(groups)
        groups.append(a)
    return i

# Represent b by its nested nonempty level sets S_j={v:b_v>=j}.
# At each level retain one orbit under the previous levels' stabilizer.
@lru_cache(None)
def atlas(gid,last,limit):
    G = groups[gid]
    maps,choices = {},[]
    s = 0
    while True:
        s = (s-last) & last
        if not s:
            break
        if s.bit_count()>limit or s in maps:
            continue
        if len(G)==1:
            maps[s] = (s,0)
            choices.append((s,gid))
            continue
        vals = lo[s&255,G] | hi[s>>8,G]
        images,inds = np.unique(vals,return_index=True)
        for x,p in zip(images,inv[G[inds]]):
            maps[int(x)] = (s,int(p))
        maps[s] = (s,0)
        choices.append((s,intern(G[vals==s])))
    return maps,choices

ALL = (1<<15)-1
chains = [()]
prefix = [(0,)]
gids = [0]
sizes = [0]
maps = []
edge = {}
layers = [[] for _ in range(N+1)]
layers[0].append(0)
for i,S in enumerate(chains):
    n = sizes[i]
    if n==N:
        maps.append(None)
        continue
    last = S[-1] if S else ALL
    tab,choices = atlas(gids[i],last,min(N-n,last.bit_count()))
    maps.append(tab)
    for s,gid in choices:
        j = edge[i,s] = len(chains)
        m = n+s.bit_count()
        chains.append(S+(s,))
        prefix.append(prefix[i]+(j,))
        sizes.append(m)
        gids.append(gid)
        layers[m].append(j)

for n,ids in enumerate(layers):
    assert sum(20160//len(groups[gids[i]]) for i in ids)==comb(14+n,14)
print("Multiset orbit counts by total size 0..19:",list(map(len,layers)),flush=True)

def children(i):
    S = chains[i]
    out = Counter()
    for j,s in enumerate(S):
        exclusive = s ^ (S[j+1] if j+1<len(S) else 0)
        while exclusive:
            bit = exclusive & -exclusive
            exclusive -= bit
            u = prefix[i][j]
            x = s^bit
            if x:
                c,p = maps[u][x]
                u = edge[u,c]
                for a in S[j+1:]:
                    c,q = maps[u][image(p,a) if p else a]
                    u = edge[u,c]
                    if q:
                        p = compose(q,p) if p else q
            out[u] += j+1
    assert sum(out.values())==sizes[i]
    return out

words = [sum(1<<(v-1) for v in range(1,16) if (v&u).bit_count()%2)
         for u in range(16)]
@lru_cache(None)
def support(s):
    ws = {w&s for w in words}
    rank = len(ws).bit_length()-1
    coloop = sum(w for w in ws if w.bit_count()==1)
    circuits = [w for w in ws if w and not any(z!=w and z and z&w==z for z in ws)]
    return rank,coloop,circuits

def primitive(p):
    while p and p[-1]==0:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

@lru_cache(None)
def sturm(g):
    a = primitive(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(primitive([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            j = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for k,v in enumerate(b):
                a[j+k] -= c*v
            a = primitive(a)
        if not a:
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-v for v in a])
    def variations(xs):
        s = [x>0 for x in xs if x]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(seq[0])-1,variations((-1)**(len(p)-1)*p[-1] for p in seq),variations(p[0] for p in seq)

# f_b=(-1)^r H_b. Sum f_a over nonempty proper cyclic labelled subsets
# of b to get P. By the specified recurrence and palindromicity,
# (x-1)f_b = 1-x^r + P(x)-x^r P(1/x). The empty set is accounted
# for explicitly; noncyclic states contribute zero but propagate subset sums.
w = 2*N + factorial(N).bit_length()+3
B = 1<<w
mask,half = B-1,B//2
pw = [1<<(w*i) for i in range(N+1)]
def signed_reverse(z,r):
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

prev = {0:[0]}
stats = Counter()
labelled = Counter()
short = Counter()
distinct = set()
witness = False
for n in range(1,N+1):
    now = {}
    for i in layers[n]:
        S = chains[i]
        higrank,coloop,circuits = support(S[0])
        r = n-higrank
        cyclic = not (coloop & (S[0] ^ (S[1] if len(S)>1 else 0)))
        if n==N and not cyclic:
            continue
        # A[j] sums f over all j-element subsets. A fixed j-subset
        # occurs in exactly n-j single-element deletions, with copies labelled.
        A = [0]*n
        for k,mul in children(i).items():
            src = prev[k]
            if mul==1:
                A = [a+b for a,b in zip(A,src)]
            else:
                A = [a+mul*b for a,b in zip(A,src)]
        for j in range(1,n):
            A[j],rem = divmod(A[j],n-j)
            assert rem==0
        f = 0
        if cyclic:
            P = sum(A)
            f,rem = divmod(1-pw[r]+P-signed_reverse(P,r),B-1)
            assert rem==0
            g = gamma(f if r%2==0 else -f,r)
            d,vm,v0 = sturm(g)
            if vm-v0!=d:
                b = tuple(sum((s>>(v-1))&1 for s in S) for v in range(1,16))
                print("DEFICIT: multiplicities in column order 1..15",b,
                      "dual rank",r,"gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
                witness = True
                break
            key = (higrank,r,len(g)-1,d,vm,v0)
            stats[key] += 1
            labelled[higrank,r] += 20160//len(groups[gids[i]])
            if higrank==4 and r>=9:
                distinct.add((r,g))
                cs = [u for u in circuits if 3<=sum((u&s).bit_count() for s in S)<=4]
                if any(u&v for j,u in enumerate(cs) for v in cs[:j]):
                    short[r] += 1
            if S==(ALL,) or (n==19 and S[0]==ALL and len(S)==2
                              and S[1].bit_count()==support(S[1])[0]==4):
                print("Full support, doubled independent directions:",
                      [] if len(S)==1 else [v for v in range(1,16) if S[1]>>(v-1)&1],
                      "gamma",g,"Sturm",(d,vm,v0),flush=True)
        if n<N:
            now[i] = A+[f]
    if witness:
        break
    prev = now
    if n>=13:
        print("size",n,"corank 4 rank",n-4,"cyclic orbits",
              sum(v for k,v in stats.items() if k[:2]==(4,n-4)),
              "labelled vectors",labelled[4,n-4],
              "orbits with intersecting 3-/4-circuits",short[n-4],flush=True)
else:
    print("All nonempty cyclic orbits tested:",sum(stats.values()))
    print("Distinct (rank,gamma) in corank 4 and rank >=9:",len(distinct))
    print("Departures from maximal degree, square-free, Sturm (d,0):",
          [(k,n) for k,n in sorted(stats.items()) if k[2:]!=((k[1]-1)//2,)*3+(0,)])
```

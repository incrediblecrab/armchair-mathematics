```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd
import numpy as np
import sympy as sp

# All multiplicities, not just 0/1: enumerate GL(5,2)-orbits of multisets
# of at most 15 nonzero columns. In particular this exhausts dual ranks
# 9 and 10 in corank five when the dual has no coloops.
N = 15
q = 5
forms = [sum(1 << (v-1) for v in range(1,32) if (u&v).bit_count()%2)
         for u in range(32)]

def support_atlas():
    gens = [tuple(x ^ ((((x>>i) ^ (x>>(i+1))) & 1)*(3<<i))
                  for x in range(16)) for i in range(3)]
    gens.append(tuple(x ^ ((x&1)<<1) for x in range(16)))
    elts = [tuple(range(16))]
    seen = set(elts)
    for p in elts:
        for g in gens:
            z = tuple(g[x] for x in p)
            if z not in seen:
                elts.append(z)
                seen.add(z)
    gp = np.array(elts,dtype=np.int16)
    assert len(gp)==20160
    basis = [1,2,4,8]
    pw = np.array([1,16,256,4096],dtype=np.int32)
    lookup = np.full(65536,-1,dtype=np.int32)
    lookup[gp[:,basis]@pw] = np.arange(len(gp))
    inv = lookup[np.argsort(gp,axis=1)[:,basis]@pw]
    imb = (np.uint32(1)<<gp.astype(np.uint32)).astype(np.uint16)
    def chunk(start,n):
        out = np.zeros((1<<n,len(gp)),dtype=np.uint16)
        for j in range(n):
            k = 1<<j
            out[k:2*k] = out[:k] | (imb[:,start+j]>>1)
        return out
    lo,hi = chunk(1,8),chunk(9,7)
    tr = np.zeros((16,65536),dtype=np.uint16)
    for v in range(16):
        k = 1<<v
        bit = (np.uint32(1)<<(np.arange(16,dtype=np.uint32)^v)).astype(np.uint16)
        tr[:,k:2*k] = tr[:,:k] | bit[:,None]
    tid = np.full(65536,-1,dtype=np.int16)
    back = np.full(65536,-1,dtype=np.int32)
    tables,raw = [],[]
    for t in range(65536):
        if tid[t]!=-1:
            continue
        gt = np.zeros(len(gp),dtype=np.uint16)
        for v in range(16):
            if t>>v&1:
                gt |= imb[:,v]
        for j in range(16):
            images = tr[j,gt]
            tid[images] = len(tables)
            back[images] = inv
        stab = np.flatnonzero(np.isin(gt,tr[:,t]))
        tab = np.full(32768,-1,dtype=np.int32)
        for s in range(32768):
            if tab[s]!=-1:
                continue
            tab[lo[s&255,stab] | hi[s>>8,stab]] = len(raw)
            raw.append((t<<15)|s)
        tables.append(tab)
    tables = np.array(tables)
    raw = np.array(raw,dtype=np.uint32)
    def par(x):
        t = x>>15
        a = back[t]
        return tables[tid[t],lo[x&255,a] | hi[(x>>8)&127,a]]
    best = np.arange(len(raw),dtype=np.int32)
    for u in range(1,32):
        pivot = (u&-u).bit_length()-1
        below = (1<<pivot)-1
        y = np.zeros_like(raw)
        for v in range(1,32):
            low = (v&below) | ((v>>(pivot+1))<<pivot)
            z = low | (((u&v).bit_count()%2)<<4)
            y |= ((raw>>(v-1))&1)<<(z-1)
        best = np.minimum(best,par(y))
    assert np.array_equal(best[best],best) and len(set(best))==1372
    @lru_cache(None)
    def canonical(s):
        return int(raw[best[par(s)]])
    return sorted(int(raw[i]) for i in set(best) if 0<int(raw[i]).bit_count()<=N), canonical

reps,canonical = support_atlas()

# Recover actual transporters on first-level supports. At each independent
# basis extension require the whole new coset to have matching point colors.
def points(s):
    while s:
        b = s&-s
        yield b.bit_length()
        s -= b

@lru_cache(None)
def info(s):
    ws = [w&s for w in forms]
    weights = [1 << (5*w.bit_count()) for w in ws]
    col = [(0,0)] + [((s>>(v-1))&1,
                       sum(weights[u] for u in range(1,32) if (u&v).bit_count()%2))
                      for v in range(1,32)]
    cs = {}
    for v in points(s):
        cs.setdefault(col[v],[]).append(v)
    span,steps = [0],[]
    for v in sorted(points(s),key=lambda v:(len(cs[col[v]]),v)):
        if v not in span:
            new = [t^v for t in span]
            steps.append((col[v],tuple(col[t] for t in new)))
            span += new
    return cs,col,span,steps

perms = [bytes(range(32))]
pids = {perms[0]:0}
def intern(p):
    p = bytes(p)
    if all(not v or v==i for i,v in enumerate(p)):
        return 0
    j = pids.get(p)
    if j is None:
        j = pids[p] = len(perms)
        perms.append(p)
    return j

def isos(s,t):
    _,_,dom,steps = info(s)
    cs,col,_,_ = info(t)
    def go(span,depth):
        if depth==len(steps):
            z = bytearray(32)
            for x,y in zip(dom,span):
                z[x] = y
            yield intern(z)
            return
        c,colors = steps[depth]
        for v in cs[c]:
            if v in span:
                continue
            ext = [y^v for y in span]
            if all(col[y]==a for y,a in zip(ext,colors)):
                yield from go(span+ext,depth+1)
    yield from go([0],0)

@lru_cache(None)
def transport(s):
    t = canonical(s)
    return 0 if s==t else next(isos(s,t))

@lru_cache(None)
def inverse(p):
    z = bytearray(32)
    for x,y in enumerate(perms[p]):
        if y:
            z[y] = x
    return intern(z)

@lru_cache(maxsize=200000)
def act(p,s):
    if not p:
        return s
    h = perms[p]
    return sum(1<<(h[v]-1) for v in points(s))

groups = [(0,)]
gids = {groups[0]:0}
def group(g):
    key = tuple(sorted(g))
    i = gids.get(key)
    if i is None:
        i = gids[key] = len(groups)
        groups.append(key)
    return i

@lru_cache(None)
def atlas(gid,s,limit):
    maps,choices = {},[]
    g = groups[gid]
    x = s
    while x:
        if x.bit_count()<=limit and x not in maps:
            if gid==0:
                maps[x] = (x,0)
                choices.append((x,0))
            else:
                stabilizer = []
                for p in g:
                    y = act(p,x)
                    if y==x:
                        stabilizer.append(p)
                    if y not in maps:
                        maps[y] = (x,inverse(p))
                maps[x] = (x,0)
                choices.append((x,group(stabilizer)))
        x = (x-1)&s
    return maps,choices

chains,pref,gid,size,tabs,orbit = [()],[()],[-1],[0],[None],[1]
edge,single = {},{}
layers = [[] for _ in range(N+1)]
layers[0].append(0)
GORDER = 9999360
for s in reps:
    i = single[s] = len(chains)
    n = s.bit_count()
    gl = group(isos(s,s))
    rank = len(info(s)[3])
    # Kernel of the restriction GL(5,2)_S -> Aut(span S,S).
    fixing = 1
    for j in range(rank,5):
        fixing *= 32-(1<<j)
    w,rem = divmod(GORDER,fixing*len(groups[gl]))
    assert rem==0
    chains.append((s,)); pref.append((0,i)); gid.append(gl)
    size.append(n); tabs.append(None); orbit.append(w); layers[n].append(i)

for i,S in enumerate(chains):
    if not S or size[i]==N:
        continue
    tab,choices = atlas(gid[i],S[-1],min(N-size[i],S[-1].bit_count()))
    tabs[i] = tab
    for s,gl in choices:
        j = edge[i,s] = len(chains)
        n = size[i]+s.bit_count()
        chains.append(S+(s,)); pref.append(pref[i]+(j,)); gid.append(gl)
        size.append(n); tabs.append(None); layers[n].append(j)
        orbit.append(orbit[i]*(len(groups[gid[i]])//len(groups[gl])))
for n,I in enumerate(layers):
    assert sum(orbit[i] for i in I)==comb(n+30,30)
print("All multiset orbits by size 0..15:",list(map(len,layers)),flush=True)

def children(i):
    S = chains[i]
    out = Counter()
    for j,s in enumerate(S):
        exclusive = s^(S[j+1] if j+1<len(S) else 0)
        while exclusive:
            bit = exclusive&-exclusive
            exclusive -= bit
            u = pref[i][j]
            x = s^bit
            if x:
                tail = list(S[j+1:])
                if j==0:
                    u = single[canonical(x)]
                    p = transport(x) if tail else 0
                else:
                    z,p = tabs[u][x]
                    u = edge[u,z]
                for h in range(len(tail)):
                    if p:
                        tail[h:] = [act(p,a) for a in tail[h:]]
                    z,p = tabs[u][tail[h]]
                    u = edge[u,z]
            out[u] += j+1
    assert sum(out.values())==size[i]
    return out

@lru_cache(None)
def support(s):
    words = set(w&s for w in forms)
    coloops = sum(w for w in words if w.bit_count()==1)
    cs = [w for w in words if w and not any(z!=w and z and z&w==z for z in words)]
    return len(words).bit_length()-1,coloops,cs

def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

@lru_cache(None)
def sturm(g):
    p = prim(list(g))
    seq = [p]
    if len(p)>1:
        seq.append(prim([i*p[i] for i in range(1,len(p))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            d = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*x for x in a]
            for i,v in enumerate(b):
                a[d+i] -= c*v
            a = prim(a)
        if not a:
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-x for x in a])
    def variations(xs):
        signs = [x>0 for x in xs if x]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return len(p)-1,variations((-1)**(len(a)-1)*a[-1] for a in seq),variations(a[0] for a in seq)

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
    a = [(h>>(w*i))&mask for i in range(r)]
    assert h>>(w*r)==0 and a==a[::-1] and a[0]>0
    g = []
    for j in range((r-1)//2+1):
        g.append(a[j]-sum(v*comb(r-1-2*k,j-k) for k,v in enumerate(g)))
    assert min(g)>=0
    while not g[-1]:
        g.pop()
    return tuple(g)

prev = {0:([0],[1])}
stats,lab,short,triangle = Counter(),Counter(),Counter(),Counter()
distinct = set()
example = False
deficit = False
for n in range(1,N+1):
    now = {}
    for i in layers[n]:
        S = chains[i]
        rank,coloops,cs = support(S[0])
        r = n-rank
        cyclic = not (coloops & (S[0]^(S[1] if len(S)>1 else 0)))
        if not cyclic and n==N:
            continue
        A,I = [0]*n,[0]*(min(n,5)+1)
        for t,m in children(i).items():
            src,ind = prev[t]
            for j,a in enumerate(src):
                A[j] += m*a
            for j,a in enumerate(ind):
                I[j] += m*a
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
            P = sum(A)
            f,rem = divmod(1-pw[r]+P-reverse(P,r),B-1)
            assert rem==0
            g = gamma((-1)**r*f,r)
            assert g[0]==sum((-1)**(rank-j)*a for j,a in enumerate(I) if a)
            d,vm,v0 = sturm(g)
            if vm-v0!=d:
                print("DEFICIT: column/multiplicity",
                      [(v,sum(s>>(v-1)&1 for s in S)) for v in points(S[0])],
                      "dual rank",r,"gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
                deficit = True
                break
            key = (rank,r,len(g)-1,d,vm,v0)
            stats[key] += 1
            lab[rank,r] += orbit[i]
            if rank==5 and r>=9:
                distinct.add((r,g))
                lengths = {c:sum((c&s).bit_count() for s in S) for c in cs}
                small = [c for c in cs if 3<=lengths[c]<=4]
                pairs = [(u,v) for j,u in enumerate(small) for v in small[:j] if u&v]
                short[r] += bool(pairs)
                tri = any(lengths[u]==lengths[v]==3 for u,v in pairs)
                triangle[r] += tri
                if tri and n==N and len(S)>=3 and min(lengths.values())==3 and not example:
                    example = True
                    print("Simple dual with intersecting triangles; column/multiplicity",
                          [(v,sum(s>>(v-1)&1 for s in S)) for v in points(S[0])],
                          "gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
        if n<N:
            now[i] = (A+[f],I)
    if deficit:
        break
    prev = now
else:
    print("Nonempty cyclic orbits tested:",sum(stats.values()))
    print("Departures from maximal square-free degree and variations (d,0):",
          [(k,n) for k,n in stats.items() if k[2:]!=((k[1]-1)//2,)*3+(0,)])
    print("Corank 5: (dual rank, cyclic orbits, labelled multiplicity vectors,"
          " intersecting 3/4-circuit orbits, intersecting triangle orbits)")
    for r in range(1,N-4):
        print((r,sum(n for k,n in stats.items() if k[:2]==(5,r)),lab[5,r],
               short[r] if r>=9 else None,triangle[r] if r>=9 else None))
    print("Distinct (rank,gamma) in corank five, rank >=9:",len(distinct))
```

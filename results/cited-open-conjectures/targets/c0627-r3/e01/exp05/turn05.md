```python
import itertools as it
import math
import time
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np

start = time.monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def cells(T):
    return [(f,t) for f,m in enumerate(T) for t in bits(m)]

def metadata(T):
    g = cells(T)
    basis, free = {}, []
    for i,(f,t) in enumerate(g):
        v = (1<<f) | (t<<3)
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
        else:
            free.append(i)
    out = []
    for p in range(1024):
        r, s = [0]*3, [0]*3
        for i in bits(p):
            f,t = g[i]
            r[f] += 1
            for j in bits(t):
                s[j] += 1
        u = sum(((p>>i)&1)<<j for j,i in enumerate(free))
        out.append((tuple(r),tuple(s),u))
    return free,out

# Pivot columns can be given zero high shift: subtract a linear function
# of (fiber indicators, kernel parity). On any zero-sum selection this
# does not affect the top bit. For arbitrary marks it permutes mark types.
@lru_cache(None)
def mapvalues(d):
    ids = np.arange(8**d,dtype=np.uint32)
    a = np.zeros((1<<d,len(ids)),dtype=np.uint8)
    for u in range(1,1<<d):
        j = (u & -u).bit_length()-1
        a[u] = a[u^(1<<j)] ^ ((ids>>(3*j))&7).astype(np.uint8)
    return a

trans = np.array([[sum(1<<(i^w) for i in bits(m)) for w in range(8)]
                  for m in range(256)],dtype=np.uint8)

# Encode a C4^3 kernel element as low_bits + 8*high_bits.
def add(a,b):
    return a^b^(((a&b)&7)<<3)
def neg(a):
    return a^((a&7)<<3)
def encode(s):
    return sum((x&1)<<j | (((x>>1)&1)<<(3+j)) for j,x in enumerate(s))
F = (1<<64)-1
@lru_cache(maxsize=100000)
def move(m,v):
    if not v or m==F:
        return m
    return sum(1<<add(x,v) for x in bits(m))
@lru_cache(maxsize=100000)
def plus(a,b):
    if not a or not b:
        return 0
    if a.bit_count()+b.bit_count()>64:
        return F
    if a.bit_count()>b.bit_count():
        a,b = b,a
    s = 0
    for v in bits(a):
        s |= move(b,v)
        if s==F:
            break
    return s

# First close the scale-8 gap for the 30 scale-4-miss orbits from turn 4.
# All 8^10 possible mod-8 lifts of each binary-mod-4 support are included.
reps8 = [
 ((1,1,255),24),((1,2,255),72),((1,8,255),72),((1,128,255),24),
 ((1,15,31),144),((1,15,47),288),((1,15,143),144),((1,15,241),144),
 ((1,15,242),288),((1,15,248),144),((1,60,61),144),((1,60,62),144),
 ((1,60,124),144),((1,60,188),144),((1,153,155),288),((1,153,185),288),
 ((1,170,87),144),((1,170,93),288),((1,170,171),144),((1,170,174),288),
 ((1,170,213),144),((1,170,234),288),((3,85,85),72),((3,85,170),72),
 ((3,90,90),144),((6,51,51),144),((6,51,204),144),((6,60,60),144),
 ((24,15,15),72),((24,15,240),72)]
assert sum(w for _,w in reps8)==4512

@lru_cache(None)
def row4(m):
    D = [1]+[0]*20
    for v in bits(m):
        for n in range(20,0,-1):
            for d,step in enumerate((v,add(v,v),neg(v)),1):
                if d<=n:
                    D[n] |= move(D[n-d],step)
    return D

hist8 = Counter()
for T,orb in reps8:
    free,meta = metadata(T)
    W = mapvalues(len(free))
    ids = np.arange(W.shape[1])
    A,B,C = map(row4,T)
    constraints = []
    for r,s,u in meta:
        if any(x&1 for x in r+s):
            continue
        n = (40-sum(r))//2
        # x=p+2y, y in [0,3]. For fixed p the length and each row
        # residue of y are forced. Record ALL attainable kernel sums.
        K = 0
        for i in range((-r[0]//2)%4,n+1,4):
            for j in range((-r[1]//2)%4,n-i+1,4):
                k = n-i-j
                assert (2*k+r[2])%8==0
                K |= plus(plus(A[i],B[j]),C[k])
        base = encode(tuple(-x//2 for x in s))
        mask = sum(((K>>(base^(w<<3)))&1)<<w for w in range(8))
        constraints.append((mask,u))
    for mask,u in sorted(constraints,key=lambda a:-a[0].bit_count()):
        ids = ids[((np.uint16(mask)>>W[u,ids])&1)==0]
        if not len(ids):
            break
    hist8["labelled lifts"] += orb*8**10
    hist8["bulk misses"] += len(ids)*orb*8**(10-len(free))
    if len(ids):
        print("scale-8 bulk miss",T,"normalized maps",len(ids),
              "example id",int(ids[0]),"free cells",free,flush=True)
print("scale-8 on the 4512 hard supports:",dict(hist8),flush=True)

# Broaden the exponent-4 search: binary MOD 2, with no restriction
# whatsoever on the kernel residues mod 4 except distinct parity within
# each fiber. Ten bulk types times three copies, plus five arbitrary marks.
# Orbit reduction: independent translations in the three fibers, common
# GL(3,2) on kernel parity, and permutation of fibers. All lift mod 4.
def image(m,f):
    return sum(1<<f[i] for i in bits(m))
tr = [{image(m,[i^a for i in range(8)]) for a in range(8)} for m in range(256)]
can = [min(s) for s in tr]
reduced = sorted(set(can))
gs = []
for a,b,c in it.permutations(range(1,8),3):
    f = [(a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0) for i in range(8)]
    if len(set(f))==8:
        gs.append({m:can[image(m,f)] for m in reduced})
seen = set()
reps = []
for T in it.combinations_with_replacement(reduced,3):
    if T in seen or sum(x.bit_count() for x in T)!=10:
        continue
    orbit = {tuple(sorted(g[x] for x in T)) for g in gs}
    assert not orbit & seen
    seen.update(orbit)
    wt = sum(len(set(it.permutations(U)))*math.prod(len(tr[x]) for x in U) for U in orbit)
    reps.append((T,wt))
assert sum(w for _,w in reps)==math.comb(24,10)
print("arbitrary mod-4 lifts: support orbits",len(reps),flush=True)

def setup(T):
    free,meta = metadata(T)
    ys = defaultdict(int)
    ps = []
    for r,s,u in meta:
        rp = sum((x&1)<<j for j,x in enumerate(r))
        v = encode(tuple(-x for x in s))
        ys[sum(r),rp] |= 1<<(v&7)
        ps.append((r,sum(r),v&7,v>>3,u))
    @lru_cache(None)
    def templates(h):
        # For a given number of marks in each fiber, collect possible
        # total marked kernel sums. For each p, exactly sum(y) is forced.
        out = [[] for _ in range(8)]
        for r,l,lo,hi,u in ps:
            row = tuple(x+y for x,y in zip(r,h))
            if any(x&1 for x in row):
                continue
            yp = sum(((x//2)&1)<<j for j,x in enumerate(row))
            # y is a binary subset independent of p since bulk cap is 3.
            ysums = ys.get(((20-sum(h)-l)//2,yp),0)
            if ysums:
                out[lo].append((u,int(trans[ysums,hi])))
        return out
    return free,templates

stats = Counter()
todo = []
for T,wt in reps:
    free,templ = setup(T)
    W = mapvalues(len(free))
    ids = np.arange(W.shape[1])
    for u,m in templ((0,0,0))[0]:
        ids = ids[((np.uint16(m)>>W[u,ids])&1)==0]
        if not len(ids):
            break
    fac = wt*8**(10-len(free))
    stats["all labelled bulk lifts"] += fac*W.shape[1]
    stats["bulk misses"] += fac*len(ids)
    if not len(ids):
        continue
    bad = np.zeros(len(ids),dtype=bool)
    nholes = np.zeros(len(ids),dtype=np.int32)
    pop = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    for f in range(3):
        h = tuple(int(j==f) for j in range(3))
        for terms in templ(h):
            have = np.zeros(len(ids),dtype=np.uint8)
            for u,m in terms:
                have |= trans[m,W[u,ids]]
            bad |= have!=255
            nholes += 8-pop[have]
    stats["lifts with an avoiding single mark"] += fac*int(bad.sum())
    stats["labelled avoiding (bulk,single mark)"] += fac*int(nholes.sum())
    if bad.any():
        todo.append((T,wt,ids[bad].tolist()))
assert stats["all labelled bulk lifts"] == math.comb(24,10)*8**10
print("q=4 generalized bulk and one-mark exact counts",dict(stats),
      "normalized maps needing deeper search",sum(len(ids) for _,_,ids in todo),flush=True)

# Search the residual families, allowing equal marks. A prefix is extended
# iff no marked subset can yet be completed by the bulk to a length-20 zero.
class Budget(Exception):
    pass
def avoiding(T,free,templ,code):
    W = mapvalues(len(free))
    @lru_cache(None)
    def target(h):
        z = 0
        for lo,terms in enumerate(templ(h)):
            m = 0
            for u,b in terms:
                m |= int(trans[b,W[u,code]])
            for hi in bits(m):
                z |= 1<<(lo+8*hi)
        return z
    @lru_cache(None)
    def blocked(h,v):
        b = 0
        for f in range(3):
            nh = tuple(x+(j==f) for j,x in enumerate(h))
            b |= move(target(nh),neg(v))<<(64*f)
        return b
    calls = 0
    def dfs(avail,sub,path):
        nonlocal calls
        calls += 1
        if calls%128==0 and time.monotonic()-start>255:
            raise Budget
        while avail:
            bit = avail & -avail
            t = bit.bit_length()-1
            if len(path)==4:
                return path+(t,)
            f,v = divmod(t,64)
            new = {(tuple(x+(j==f) for j,x in enumerate(h)),add(w,v)) for h,w in sub}
            nxt = avail
            for h,w in new:
                nxt &= ~blocked(h,w)
                if not nxt:
                    break
            if nxt:
                hit = dfs(nxt,sub|new,path+(t,))
                if hit is not None:
                    return hit
            avail -= bit
    h = (0,0,0)
    return dfs(((1<<192)-1)&~blocked(h,0),{(h,0)},())

def exact_N(T,free,code,path):
    # Independent indexed-count certificate directly on the 35 elements.
    g = cells(T)
    for j,i in enumerate(free):
        f,v = g[i]
        g[i] = f,v|(((code>>(3*j))&7)<<3)
    seq = g*3+[divmod(t,64) for t in path]
    D = {(0,0,0,0):1}
    for f,v in seq:
        E = D.copy()
        for (n,a,b,s),c in D.items():
            if n<20:
                k = (n+1,(a+(f==1))%4,(b+(f==2))%4,add(s,v))
                E[k] = E.get(k,0)+c
        D = E
    return D.get((20,0,0,0),0),g

completed = 0
try:
    for T,wt,ids in todo:
        free,templ = setup(T)
        for code in ids:
            if time.monotonic()-start>255:
                raise Budget
            hit = avoiding(T,free,templ,code)
            if hit is not None:
                N,g = exact_N(T,free,code,hit)
                assert N==0
                print("COUNTEREXAMPLE q=4 k=r=5; (fiber,kernel code),",
                      "bulk 3 copies each",g,"marks",[divmod(t,64) for t in hit],
                      "kernel coord j = bit_j + 2*bit_(3+j); exact indexed N20 =",N,flush=True)
                raise SystemExit
            completed += 1
except Budget:
    print("deeper search budget reached",flush=True)
print("residual normalized maps excluded with five marks:",completed,
      "of",sum(len(ids) for _,_,ids in todo),flush=True)
```

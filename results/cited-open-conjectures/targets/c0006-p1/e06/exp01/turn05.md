```python
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
n = (5, 5, 5, 4, 5)
u, v, center = 0, 4, 2
sizes = ((1,1), (1,2), (2,1), (2,2), (3,1), (4,1))

def below(c, z):
    return c & ((1 << (z.bit_length()-1))-1) if z else 0

def advance(c, A):
    a,b,d,e = A
    return a|below(c,c), b|below(c,c&a), d|below(c,c&b), e|below(c,c&d)

Z = (0,0,0,0)
T = [(0,)*3]*2
intern = {}

@lru_cache(None)
def triple(counts):
    rem = list(counts)
    pos = [0]*3
    def visit(k,A):
        if k == sum(counts):
            return 1
        full = (1<<k)-1
        cs = (full^pos[2],full,full^pos[0])
        if any(rem[x] and (c&A[3])>(c&-c) for x,c in enumerate(cs)):
            return 0
        kids = [0]*3
        for x,c in enumerate(cs):
            if rem[x]:
                rem[x] -= 1
                pos[x] ^= 1<<k
                kids[x] = visit(k+1,advance(c,A))
                pos[x] ^= 1<<k
                rem[x] += 1
        key = tuple(kids)
        if not any(key):
            return 0
        if key not in intern:
            intern[key] = len(T)
            T.append(key)
        return intern[key]
    return visit(0,Z)

def ordinary(n):
    roots = []
    updates = [[] for _ in n]
    red = [(1<<((i-1)%5))|(1<<((i+1)%5)) for i in range(5)]
    for i in range(5):
        a,b,c = i,(i+3)%5,(i+1)%5
        if n[a]>n[c]:
            a,c = c,a
        roots.append(triple((n[a],n[b],n[c])))
        for t,x in enumerate((a,b,c)):
            updates[x].append((i,t))
    tens = [(i,j) for i,j in combinations(range(5),2) if not (red[i]>>j&1) and n[i]+n[j]==10]
    ok = [not any(not (s & ((1<<i)|(1<<j))) and (s&~red[i]) and (s&~red[j])
                  for i,j in tens) for s in range(32)]
    W = [(0,)*5]*2
    table = {}
    @lru_cache(None)
    def join(states,seen):
        if all(x==1 for x in states):
            return 1
        kids = [0]*5
        for x in range(5):
            ns = seen|1<<x
            if not ok[ns]:
                continue
            t = list(states)
            for i,sym in updates[x]:
                t[i] = T[t[i]][sym]
                if not t[i]:
                    break
            else:
                kids[x] = join(tuple(t),ns)
        key = tuple(kids)
        if not any(key):
            return 0
        if key not in table:
            table[key] = len(W)
            W.append(key)
        return table[key]
    root = join(tuple(roots),0)
    join.cache_clear()
    pos = [0]*5
    rem = list(n)
    out = []
    def visit(node,k,w,seen,cut,A):
        if node==1:
            assert k==24
            out.append(w)
            return
        cs = [((1<<k)-1) ^ (pos[x-1]|pos[(x+1)%5]) for x in range(5)]
        if any(rem[x] and ((c&A[3])>(c&-c) or ((c&A[3])>>cut))
               for x,c in enumerate(cs)):
            return
        for x,child in enumerate(W[node]):
            if child:
                rem[x] -= 1
                pos[x] ^= 1<<k
                visit(child,k+1,w+(x,),seen|1<<x,
                      k+1 if cut==25 and (seen&red[x]) else cut,advance(cs[x],A))
                pos[x] ^= 1<<k
                rem[x] += 1
    visit(root,0,(),0,25,Z)
    return np.asarray(out,dtype=np.uint8)

def certificate(w,B):
    w = tuple(map(int,w))
    N = len(w)
    r = [[not B[x,y] for y in w] for x in w]
    mask = sum(int(r[i][j])<<k for k,(i,j) in enumerate(combinations(range(N),2)))
    tri = sum(r[i][j] and r[j][k] and r[i][k] for i,j,k in combinations(range(N),3))
    ap = sum(not (r[a][k] or r[k][b] or r[b][j] or r[j][c] or r[c][i] or
                  r[i][d] or r[d][h] or r[h][e] or r[e][g] or r[g][f])
             for a,b,c,d,e,f,g,h,i,j,k in combinations(range(N),11))
    print("CERTIFICATE N",N,"word",w,"red mask",f"0x{mask:0{(comb(N,2)+3)//4}x}",
          "edges",mask.bit_count(),"red triangles",tri,"/",comb(N,3),
          "blue AP11",ap,"/",comb(N,11),flush=True)
    assert (tri,ap)==(0,0)

base = ordinary(n)
print("ordinary words regenerated",len(base),"elapsed",round(monotonic()-start,1),flush=True)
assert len(base)==4752
pent = np.array([[(i-j)%5 not in (1,4) for j in range(5)] for i in range(5)])
certificate(base[0],pent)

# Classes 5,6 denote the mask-1 subclasses of u,v. Class 7 is the
# exception. For intermediate tests keep (5,6) red and let all undecided
# ordinary vertices be red to 7: finding a BLUE path there is sound,
# even though the intermediate red graph need not be triangle-free.
def colors(full):
    orig = (0,1,2,3,4,u,v)
    B = np.ones((8,8),dtype=np.uint8)
    for i,a in enumerate(orig):
        for j,b in enumerate(orig):
            B[i,j] = pent[a,b]
        B[7,i] = B[i,7] = i not in (5,6,center)
    B[5,6] = B[6,5] = full
    return B

ordbit = np.zeros_like(base)
for x in (u,v):
    loc = base==x
    ordbit[loc] = 1 << (loc.cumsum(axis=1)[loc]-1)
rank = np.arange(25)[None,:]
low = ((np.uint32(1)<<np.arange(25,dtype=np.uint32))-1)[None,:]
Bu,Bf = colors(False),colors(True)

def words(ids,slots,mu,mv):
    jj = np.minimum(rank-(rank>slots[:,None]),23)
    w = base[ids[:,None],jj]
    b = ordbit[ids[:,None],jj]
    w[(w==u) & ((b&mu[:,None])!=0)] = 5
    w[(w==v) & ((b&mv[:,None])!=0)] = 6
    w[rank==slots[:,None]] = 7
    return w

def avoid(w,B):
    # For each possible outer maximum j, C gives its earlier blue
    # neighbours. z marks those that can start the previous odd path
    # strictly before j. Choosing a smaller blue neighbour prepends
    # two vertices. Prefix unions allow the next maximum to skip ranks.
    M = len(w)
    p = np.empty((M,8),dtype=np.uint32)
    for x in range(8):
        p[:,x] = np.packbits(B[x,w],axis=1,bitorder="little").view("<u4")[:,0]
    c = p[np.arange(M)[:,None],w] & low
    z = c
    for _ in range(4):
        # z|1 is below 2^24, so binary32 represents it exactly.
        f = (z|np.uint32(1)).astype(np.float32)
        top = (f.view(np.uint32)&np.uint32(0x7f800000)).view(np.float32).astype(np.uint32)
        d = c & (top-np.uint32(1))
        z = np.zeros_like(c)
        z[:,1:] = c[:,1:] & np.bitwise_or.accumulate(d[:,:-1],axis=1)
    return ~np.any(z>(c&(-c)),axis=1)

def scalar(w,B):
    A = Z
    for j,x in enumerate(w):
        c = sum(1<<i for i in range(j) if B[x,w[i]])
        if (c&A[3])>(c&-c):
            return False
        A = advance(c,A)
    return True

rng = np.random.default_rng(413)
sample = rng.integers(0,8,(200,25),dtype=np.uint8)
for B in (Bu,Bf):
    assert np.array_equal(avoid(sample,B),[scalar(w,B) for w in sample])

def scan(parents,choices,which,B):
    kept = []
    width = len(choices)
    choices = np.asarray(choices,dtype=np.int32)
    total = len(parents)*width
    for lo in range(0,total,2048):
        ix = np.arange(lo,min(lo+2048,total),dtype=np.int32)
        records = parents[ix//width].copy()
        records[:,which] = choices[ix%width]
        w = words(*records.T)
        passed = avoid(w,B)
        if passed.any():
            if B is Bf:
                certificate(w[np.flatnonzero(passed)[0]],B)
                raise SystemExit(0)
            kept.append(records[passed])
    return np.concatenate(kept) if kept else np.empty((0,4),dtype=np.int32)

def masks(t,k):
    return [s for s in range(1<<t) if s.bit_count()==k]

seed = np.zeros((len(base),4),dtype=np.int32)
seed[:,0] = np.arange(len(base))
seed[:,2:] = ((1<<n[u])-1,(1<<n[v])-1)
possible = scan(seed,range(25),1,Bu)
print("optimistic exception insertions",len(possible),"of",25*len(seed),flush=True)
for kv in sorted({b for a,b in sizes}):
    partial = scan(possible,masks(n[v],kv),3,Bu)
    print("fixed mask on type",v,"size",kv,"partial survivors",len(partial),flush=True)
    for ku,b in sizes:
        if b==kv:
            opts = masks(n[u],ku)
            scan(partial,opts,2,Bf)
            print("quotient selected counts",(ku,kv),"exact lifts tested",len(partial)*len(opts),
                  "survivors 0; elapsed",round(monotonic()-start,1),flush=True)
```

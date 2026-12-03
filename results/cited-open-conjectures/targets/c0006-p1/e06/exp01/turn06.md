```python
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
zero = (0, 0, 0, 0)

def below(c, z):
    return c & ((1 << (z.bit_length()-1))-1) if z else 0

def advance(c, A):
    a,b,d,e = A
    return a|below(c,c), b|below(c,c&a), d|below(c,c&b), e|below(c,c&d)

T = [(0,0,0)]*2
intern = {}

@lru_cache(None)
def triple(counts):
    rem = list(counts)
    pos = [0]*3
    length = sum(counts)
    def visit(k,A):
        if k==length:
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
    return visit(0,zero)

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
    tens = [(i,j) for i,j in combinations(range(5),2)
            if not (red[i]>>j&1) and n[i]+n[j]==10]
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
    table.clear()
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
    visit(root,0,(),0,25,zero)
    return np.asarray(out,dtype=np.uint8)

rank = np.arange(25)[None,:]
low = ((np.uint32(1)<<np.arange(25,dtype=np.uint32))-1)[None,:]

def avoid(w,B):
    # c[:,j] is the bitset of earlier blue neighbours of j.
    p = np.empty((len(w),8),dtype=np.uint32)
    for x in range(8):
        p[:,x] = np.packbits(B[x,w],axis=1,bitorder="little").view("<u4")[:,0]
    c = p[np.arange(len(w))[:,None],w] & low
    z = c
    for _ in range(4):
        # d[:,j] marks possible smallest ranks of an odd path whose
        # maximum is j. Each round extends the preceding path by i,j.
        spread = z.copy()
        for shift in (1,2,4,8,16):
            spread |= spread >> shift
        d = c & (spread>>1)
        z = np.zeros_like(c)
        z[:,1:] = c[:,1:] & np.bitwise_or.accumulate(d[:,:-1],axis=1)
    return ~np.any(z>(c&(-c)),axis=1)

def certificate(w,B):
    w = tuple(map(int,w))
    r = [[not B[a,b] for b in w] for a in w]
    mask = sum(int(r[i][j])<<k for k,(i,j) in enumerate(combinations(range(25),2)))
    tri = sum(r[i][j] and r[j][k] and r[i][k] for i,j,k in combinations(range(25),3))
    ap = sum(not (r[a][k] or r[k][b] or r[b][j] or r[j][c] or r[c][i] or
                  r[i][d] or r[d][h] or r[h][e] or r[e][g] or r[g][f])
             for a,b,c,d,e,f,g,h,i,j,k in combinations(range(25),11))
    print("CANDIDATE word",w,"red mask",f"0x{mask:075x}","red edges",mask.bit_count(),
          "red triangles",tri,"/",comb(25,3),"blue AP11",ap,"/",comb(25,11),flush=True)
    assert tri==ap==0

def run(n,expected,u,v,center,perm,redrows,sizes):
    base = ordinary(n)
    assert len(base)==expected
    print("ordinary profile",n,"regenerated",len(base),"words; elapsed",
          round(monotonic()-start,1),flush=True)

    # In the exact graph the selected subclasses 5,6 lose their mutual
    # red join because both are red to exception 7.
    orig = (0,1,2,3,4,u,v)
    Bf = np.ones((8,8),dtype=np.uint8)
    for i,a in enumerate(orig):
        for j,b in enumerate(orig):
            Bf[i,j] = (a-b)%5 not in (1,4)
        Bf[i,7] = Bf[7,i] = i not in (5,6,center)
    Bf[5,6] = Bf[6,5] = 1
    assert tuple(sum(int(not Bf[x,y])<<j for j,y in enumerate(perm))
                 for x in perm)==redrows

    # Optimistic graph: keep the original red join; all undecided
    # vertices may be red to 7. A blue path survives every refinement.
    Bu = Bf.copy()
    Bu[5,6] = Bu[6,5] = 0
    ordbit = np.zeros_like(base)
    for x in (u,v):
        loc = base==x
        ordbit[loc] = 1 << (loc.cumsum(axis=1)[loc]-1)

    def words(ids,slots,mu,mv):
        jj = np.minimum(rank-(rank>slots[:,None]),23)
        w = base[ids[:,None],jj]
        b = ordbit[ids[:,None],jj]
        w[(w==u) & ((b&mu[:,None])!=0)] = 5
        w[(w==v) & ((b&mv[:,None])!=0)] = 6
        w[rank==slots[:,None]] = 7
        return w

    def scan(parents,choices,which,B):
        kept = []
        choices = np.asarray(choices,dtype=np.int32)
        width = len(choices)
        total = len(parents)*width
        for lo in range(0,total,2048):
            ix = np.arange(lo,min(lo+2048,total),dtype=np.int32)
            rec = parents[ix//width].copy()
            rec[:,which] = choices[ix%width]
            w = words(*rec.T)
            passed = avoid(w,B)
            if passed.any():
                if B is Bf:
                    certificate(w[np.flatnonzero(passed)[0]],B)
                    raise SystemExit(0)
                kept.append(rec[passed])
        return np.concatenate(kept) if kept else np.empty((0,4),dtype=np.int32)

    def masks(t,k):
        return [s for s in range(1<<t) if s.bit_count()==k]

    seed = np.zeros((len(base),4),dtype=np.int32)
    seed[:,0] = np.arange(len(base))
    seed[:,2:] = ((1<<n[u])-1,(1<<n[v])-1)
    possible = scan(seed,range(25),1,Bu)
    print("optimistic exception insertions",len(possible),"of",25*len(seed),flush=True)
    for ku in sorted({a for a,b in sizes}):
        partial = scan(possible,masks(n[u],ku),2,Bu)
        print("selected",ku,"on type",u,"optimistic partial survivors",len(partial),flush=True)
        for a,kv in sizes:
            if a!=ku:
                continue
            weights = list(n)+[ku,kv,1]
            weights[u] -= ku
            weights[v] -= kv
            cw = tuple(weights[i] for i in perm)
            edges = sum(cw[i]*cw[j] for i,j in combinations(range(8),2) if redrows[i]>>j&1)
            assert edges in (120,121)
            opts = masks(n[v],kv)
            scan(partial,opts,3,Bf)
            print("quotient weights",cw,"red edges",edges,
                  "exact lifts tested",len(partial)*len(opts),"survivors 0; elapsed",
                  round(monotonic()-start,1),flush=True)

run((5,6,5,4,4),32232,0,1,3,(0,5,1,6,2,3,4,7),
    (76,196,19,145,44,208,35,42),((1,2),(1,3),(1,4),(1,5),(2,2)))
run((4,6,6,4,4),29892,1,2,4,(0,1,5,2,6,3,4,7),
    (70,25,137,38,162,88,161,84),((2,2),))
```

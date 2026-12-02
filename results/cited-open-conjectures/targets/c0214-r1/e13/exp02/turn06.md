```python
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np

def parts(s):
    return tuple(i+1 for i in reversed(range(s.bit_length())) if s >> i & 1)

def sweeps(n):
    S = 1 << n
    edges = {}
    for u in range(S):
        free = ((u << 1) | 1) & ~u & (S-1)
        while free:
            bit = free & -free
            free ^= bit
            row = (u // (2*bit)).bit_count()
            a,b = edges.setdefault((row,row+bit.bit_length()-1),([],[]))
            a.append(u)
            b.append((u | bit) ^ (bit >> 1))
    return [(np.array(a),np.array(b)) for _,(a,b) in sorted(edges.items())]

def pack(W):
    a,b = int(W.min()),int(W.max())
    if a==b==0:
        return None
    if a>=0:
        typ = np.uint8 if b<256 else np.uint16 if b<65536 else np.uint32
        assert b<2**32
    else:
        typ = np.int8 if -128<=a and b<128 else np.int16 if -32768<=a and b<32768 else np.int32
        assert -2**31<=a and b<2**31
    return W.astype(typ,order='C')

def run(N):
    start = monotonic()
    n,D = N-1,2*(N-1)
    S = 1 << n
    k = min(128,S)
    T = S//k
    E = sweeps(n)
    v = np.arange(S)
    link = np.array([s | (1 << ((S-1-s).bit_length()-1)) if s<S-1 else s for s in range(S)])
    grid = [[None]*T for _ in range(T)]
    half = [[None]*T for _ in range(T)]
    for j in range(T):
        for col,row in enumerate(link[j*k:(j+1)*k]):
            i,h = divmod(int(row),k)
            if grid[i][j] is None:
                grid[i][j] = np.zeros((k,k),dtype=np.uint8)
            grid[i][j][h,col] = 1
            half[i][j] = grid[i][j]
    target = 1 << n
    maxbytes = 0
    for z in range(1,n+1):
        for j in range(T):
            W = np.zeros((S,k),dtype=np.int64)
            for i,G in enumerate(grid):
                if G[j] is not None:
                    W[i*k:(i+1)*k] = G[j]
            for a,b in E:
                W[a] -= W[b]
            for i,G in enumerate(grid):
                G[j] = pack(W[i*k:(i+1)*k])
        for i,G in enumerate(grid):
            lo = i*k
            W = np.zeros((S,k),dtype=np.int64)
            for j,g in enumerate(G):
                if g is not None:
                    W[j*k:(j+1)*k] = g.T
            for a,b in E:
                W[b] += W[a]
            W *= -1
            keep = v[(lo<=link)&(link<lo+k)]
            W[keep,link[keep]-lo] += comb(D+1,z)
            assert W.min()>=0 and W.max()<=comb(D,z), (N,z,i,int(W.min()),int(W.max()))
            for j in range(T):
                b = W[j*k:(j+1)*k].T
                G[j] = pack(b)
                if z<n and G[j] is not None:
                    h = half[i][j]
                    half[i][j] = pack(np.minimum(target+1,b if h is None else b+h))
        used = sum(x.nbytes for M in (grid,half) for row in M for x in row if x is not None)
        maxbytes = max(maxbytes,used)
    # P_j + A^{-1} P_{j-1} A = binom(D+1,j) H0. Reflection transposes
    # and reverses the two axes; it fixes X and A and sends H0 to X A^{-1}.
    # Thus central symmetry verifies the reflected half satisfies the
    # recurrence all the way through j=D+1, with P_{D+1}=0.
    rows = np.zeros((S,N+1),dtype=np.int16)
    for s in range(S):
        p = parts(s)
        rows[s,:len(p)] = p
    counts = dict(valid=0,connected=0,trimmed_connected=0,below=0,equal=0,
                  above=0,center_only_equal=0)
    firstbelow = firstequal = None
    for i,G in enumerate(grid):
        mu = rows[i*k:(i+1)*k]
        for j,g in enumerate(G):
            rev = grid[T-j-1][T-i-1]
            assert (rev is None)==(g is None)
            if g is not None:
                assert np.array_equal(g,rev[::-1,::-1].T)
            la = np.zeros((k,N+1),dtype=np.int16)
            la[:,0] = N
            la[:,1:] = rows[j*k:(j+1)*k,:N]
            ok = np.ones((k,k),dtype=bool)
            conn = ok.copy()
            lower = np.zeros_like(ok)
            for q in range(N-1,-1,-1):
                u,L = mu[:,q,None],la[:,q]
                ok &= u<=L
                conn &= ~lower | ((u<L)&(u<=la[:,q+1]))
                lower |= u<L
            conn &= ok
            last = (la>0).sum(axis=1)-1
            trimmed = mu[:,last]<la[np.arange(k),last]
            off = np.zeros((k,k),dtype=np.int32)
            if half[i][j] is not None:
                off += half[i][j]
            other = half[T-j-1][T-i-1]
            if other is not None:
                off += other[::-1,::-1].T
            mid = off if g is None else off+g
            assert np.array_equal(conn,mid>0)
            below,equal,above = conn&(mid<target),conn&(mid==target),mid>target
            single = equal&(off==0)
            counts['valid'] += int(ok.sum())
            counts['connected'] += int(conn.sum())
            counts['trimmed_connected'] += int((conn&trimmed).sum())
            for key,sel in [('below',below),('equal',equal),('above',above),('center_only_equal',single)]:
                counts[key] += int(sel.sum())
            if firstbelow is None and np.any(below):
                a,b = np.argwhere(below)[0]
                firstbelow = ((N,)+parts(int(j*k+b)),parts(int(i*k+a)),int(mid[a,b]))
            if firstequal is None and np.any(single):
                a,b = np.argwhere(single)[0]
                firstequal = ((N,)+parts(int(j*k+b)),parts(int(i*k+a)))
    # With nonnegative degree-D coefficients, integral >= sum(P_j) /
    # ((D+1)*binom(D,n)), sharply iff no off-center term occurs.
    print("width",N,counts,"first below (uncapped sum)",firstbelow,
          "first center-only equality",firstequal,"staircase linear",
          Fraction(target,(D+1)*comb(D,n)),"max packed MiB",maxbytes//2**20,
          "seconds",round(monotonic()-start,1),flush=True)
    return monotonic()-start

start = monotonic()
run(13)
elapsed14 = run(14)
if monotonic()-start+5.4*elapsed14<278:
    run(15)
```

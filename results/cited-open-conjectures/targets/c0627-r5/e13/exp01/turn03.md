```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np

W = 1024
U = (1 << W) - 1
V = np.arange(W, dtype=np.int16)
def add(x, y):
    return x ^ y ^ (((x & y) & 341) << 1)
def neg(x):
    return x ^ ((x & 341) << 1)
A = add(V[:, None], V[None, :])
D = add(neg(V[:, None]), V[None, :])
def bits(xs):
    return sum(1 << int(x) for x in xs)
def indices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b
def pack(row):
    return int.from_bytes(np.packbits(row, bitorder='little').tobytes(), 'little')

rot = {}
for k in (1,4,16,64,256):
    for t in (1,2,3):
        m = bits(i for i in range(W) if i//k % 4 < 4-t)
        rot[k,t] = m,U^m,k*t,k*(4-t)
ops = [[rot[k,x//k%4] for k in (1,4,16,64,256) if x//k%4]
       for x in range(W)]
def shift(row, x):
    for m,n,l,r in ops[x]:
        row = ((row&m)<<l) | ((row&n)>>r)
    return row
def layers(key):
    R = [1]+[0]*20
    for x in (0,1,4,16,64)+key:
        for _ in range(3):
            R = [1]+[R[i] | shift(R[i-1], x) for i in range(1,21)]
    return R
@lru_cache(None)
def attainable(h):
    rows = [1]+[0]*(len(h)-1)
    for i,c in enumerate(h):
        for _ in range(c):
            rows = [s | (rows[(a-i)%len(h)]<<1) for a,s in enumerate(rows)]
    return tuple((j,a) for a,s in enumerate(rows) for j in indices(s))
def sub(h, *classes):
    t = list(h)
    for v in classes:
        t[v] -= 1
    return tuple(t)
def hists(n,d):
    if d == 1:
        yield (n,)
    else:
        for k in range(n+1):
            for h in hists(n-k,d-1):
                yield (k,)+h

for key,d,mult in [((13,49,193),4,1), ((13,49,577),2,64), ((13,529,737),2,48)]:
    R = layers(key)
    Q = V//256 % d
    cm = [bits(V[Q==a]) for a in range(d)]
    H = cm[0]
    print("orbit",key,"size",mult,"packet holes",
          [((1024//d)-R[i].bit_count()) for i in range(9,21)],flush=True)
    shifted = [[shift(row,x) for x in range(W)] for row in R]
    hs = [h for h in hists(11,d) if not any(a==0 and R[20-j]==H for j,a in attainable(h))]
    @lru_cache(None)
    def covers(i,j):
        return np.array([(R[i]|row)==H for row in shifted[j]],dtype=bool)
    stats = Counter()
    for h in hs:
        # Mark singles which can occur, testing full cosets for the other ten.
        eligible = np.zeros(W,dtype=bool)
        for x in range(W):
            a = int(Q[x])
            if not h[a] or any(shifted[t-1][x]&1 for t in (4,20)):
                continue
            if any(((R[20-j]|shifted[19-j][x]) & cm[-b%d])==cm[-b%d]
                   for j,b in attainable(sub(h,a))):
                continue
            eligible[x] = True
        ok = eligible[:,None] & eligible[None,:]
        forbidden = np.array([bool((R[2]|R[18]) >> neg(s) & 1) for s in range(W)])
        ok &= ~forbidden[A]
        for a,b in product(range(d),repeat=2):
            xs,ys = np.flatnonzero((Q==a)&eligible),np.flatnonzero((Q==b)&eligible)
            if not len(xs) or not len(ys):
                continue
            ix = np.ix_(xs,ys)
            h2 = sub(h,a,b)
            if min(h2)<0:
                ok[ix] = False
                continue
            block = ok[ix]
            sc = (0,a,b,(a+b)%d)
            w = (0,1,1,2)
            # Indexed choices from the two fixed positions: neither, x, y, both.
            # Displacements between their sums, in the same order.
            disp = {(0,1):xs[:,None],(0,2):ys[None,:],(0,3):A[ix],
                    (1,2):D[ix],(1,3):ys[None,:],(2,3):xs[:,None]}
            for j,c in attainable(h2):
                I = [i for i in range(4) if (sc[i]+c)%d==0]
                n = 20-j
                if len(I)==1 and R[n-w[I[0]]]==H:
                    block[:] = False
                elif len(I)==2:
                    i,k = I
                    block &= ~covers(n-w[i],n-w[k])[disp[i,k]]
                elif len(I)==4:
                    for u,v in zip(*np.nonzero(block)):
                        x,y = int(xs[u]),int(ys[v])
                        if R[n]|shifted[n-1][x]|shifted[n-1][y]|shifted[n-2][add(x,y)] == H:
                            block[u,v] = False
                if not block.any():
                    break
            ok[ix] = block
        assert np.array_equal(ok,ok.T)
        cap = np.where(np.diag(ok),3,1)
        adj = [pack(row) for row in ok]
        loops = bits(np.flatnonzero(np.diag(ok)))
        def total(s):
            return s.bit_count()+2*(s&loops).bit_count()
        dom = bits(np.flatnonzero(eligible))
        while dom:
            kill = 0
            for x in indices(dom):
                s = (adj[x]|(1<<x))&dom
                if any(total(s&cm[a])<k for a,k in enumerate(h)):
                    kill |= 1<<x
            if not kill:
                break
            dom ^= kill
        if not dom:
            stats["pair cosine/core exclusion"] += 1
            continue
        # Exact weighted clique feasibility with residue quotas. Including x
        # can use its entire admissible pair capacity, since this is only a
        # necessary condition and excess terms can always be discarded.
        calls = [0]
        def clique(s,need):
            calls[0] += 1
            if calls[0]>30000:
                raise TimeoutError
            if not any(need):
                return ()
            avail = [(total(cm[a]&s)-k,a) for a,k in enumerate(need) if k]
            slack,a = min(avail)
            if slack<0:
                return None
            side = s&cm[a]
            while side:
                bit = side & -side
                x = bit.bit_length()-1
                side ^= bit
                s ^= bit
                k = min(need[a],int(cap[x]))
                t = need[:a]+(need[a]-k,)+need[a+1:]
                ans = clique(s&adj[x],t)
                if ans is not None:
                    return (x,)*k+ans
                if total(side)<need[a]:
                    break
            return None
        # Every residual histogram has an odd extra. Normalize the first such
        # extra using e5 -> e5+u, preserving all packets. For d=4 choose any
        # u in C4^4; for d=2 use even u and optionally negate e5.
        a = max((i for i in range(d) if i%2),key=lambda i:h[i])
        assert h[a]
        first = ([256*a] if d==4 else
                 [256+sum(((p>>i)&1)<<(2*i) for i in range(4)) for p in range(16)])
        try:
            witness = None
            for x in first:
                if not (dom>>x & 1):
                    continue
                k = min(h[a],int(cap[x]))
                t = h[:a]+(h[a]-k,)+h[a+1:]
                ans = clique(dom&adj[x]&~(1<<x),t)
                if ans is not None:
                    witness = (x,)*k+ans
                    break
            if witness is None:
                stats["weighted clique exclusion"] += 1
            else:
                stats["pair-feasible"] += 1
                print(" pair-feasible",h,"core",dom.bit_count(),"extras",witness,
                      "calls",calls[0],flush=True)
        except TimeoutError:
            stats["clique unresolved"] += 1
            print(" unresolved",h,"core",dom.bit_count(),flush=True)
    covers.cache_clear()
    print("representative histogram counts",dict(stats),flush=True)
```

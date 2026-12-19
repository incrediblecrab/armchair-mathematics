```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time

# With zero seed sum, adding j terms requires deleting 4+j seed terms
# of the same sum. Delete either neither mark or both (heights 1+3=0).
# For each horizontal target compute whether these deletions realise
# both even heights for every nonaffine admissible seed colouring.
start = time.monotonic()
G = 4096
ALL = (1 << G)-1
LOW = 0x555
def plus(x,y):
    return x ^ y ^ ((x & y & LOW) << 1)
def minus(x,y):
    return x ^ y ^ (((~x) & y & LOW) << 1)
def vert(i):
    return 0 if i == 0 else 4**(i-1)
seed = [vert(s%4) + 64*vert(s//4) for s in range(16) for _ in range(2)]

@lru_cache(None)
def ops(g):
    out = []
    for j in range(6):
        a,s = (g >> (2*j)) & 3,4**j
        if a:
            lo = ((1 << ((4-a)*s))-1)*(ALL//((1 << (4*s))-1))
            out.append((lo,ALL^lo,a*s,(4-a)*s))
    return out

def shift(x,g):
    for lo,hi,f,b in ops(g):
        x = ((x & lo) << f) | ((x & hi) >> b)
    return x

def put(piv,w):
    while w:
        p = w.bit_length()-1
        if p not in piv:
            piv[p] = w
            break
        w ^= piv[p]

def layers(seq):
    d = [1]+[0]*11
    for p,u in enumerate(seq,1):
        for k in range(min(p,11),0,-1):
            d[k] |= shift(d[k-1],seed[u])
    return d

# Enumerate each indexed half exactly. The representative and difference
# basis of a bin suffice to combine its affine hull with another bin's.
def bins(seq):
    ds = [{} for _ in range(len(seq)+1)]
    stack = [(0,0,0)]
    for u in seq:
        stack += [(k+1,plus(g,seed[u]),w | (1<<u)) for k,g,w in stack]
    for k,g,w in stack:
        z = ds[k].get(g)
        if z is None:
            ds[k][g] = (w,{})
        else:
            put(z[1],w^z[0])
    return [{g:(w,tuple(p.values())) for g,(w,p) in d.items()} for d in ds]

for a,b in [(0,1),(0,2),(0,10)]:
    U = [i for i in range(32) if i not in (a,b)]
    umask = sum(1<<i for i in U)
    ab = plus(seed[a],seed[b])
    affine = [umask]+[sum(1<<i for i in U if seed[i] & (1<<(2*j))) for j in range(6)]
    allowed_affine = {0}
    for f in affine:
        allowed_affine |= {x^f for x in allowed_affine}
    allowed_affine = {f for f in allowed_affine if (f&umask).bit_count()%2 == 0}
    top = 30 - (len(allowed_affine).bit_length()-1)
    assert len(allowed_affine) == 1<<(30-top)

    at = [[i for i in U if i//2==s] for s in range(16)]
    switches = [(z[:1],z[1:]) for z in at if len(z)==2]
    for r,s in combinations(range(4),2):
        for c,d in combinations(range(4),2):
            ix = [r+4*c,s+4*d,r+4*d,s+4*c]
            if all(at[i] for i in ix):
                z = [at[i][0] for i in ix]
                switches.append((z[:2],z[2:]))
    fast = []
    for L,R in switches:
        w = sum(1<<i for i in L+R)
        g = 0
        for i in L:
            g = plus(g,seed[i])
        D = layers([i for i in U if not w>>i & 1])
        fast.append((w, {t: shift(D[t-len(L)],g) |
                         shift(D[t-2-len(L)],plus(ab,g)) for t in (9,10,11)}))
    A,B = bins(U[:15]),bins(U[15:])
    core = layers(U)
    for t in (11,10,9):
        assert core[t] == ALL
        switches_t = [(w,c[t].to_bytes(512,"little")) for w,c in fast]
        hist = Counter()
        exceptional = []
        slow = 0
        for y in range(G):
            # sum h_U=0 is one additional orthogonality equation.
            piv = {}
            put(piv,umask)
            for w,bb in switches_t:
                if bb[y>>3] & (1<<(y&7)):
                    put(piv,w)
                    if len(piv) == top:
                        break
            if len(piv) < top:
                slow += 1
                ref = None
                for size,target in [(t,y),(t-2,minus(y,ab))]:
                    for k in sorted(range(size+1),key=lambda k:abs(2*k-size)):
                        ak,bk = A[k],B[size-k]
                        if len(ak)>len(bk):
                            ak,bk = bk,ak
                        for g,(wa,ba) in ak.items():
                            hit = bk.get(minus(target,g))
                            if hit is None:
                                continue
                            wb,bb = hit
                            w = wa|wb
                            if ref is None:
                                ref = w
                            put(piv,w^ref)
                            for v in ba:
                                put(piv,v)
                            for v in bb:
                                put(piv,v)
                            if len(piv)==top:
                                break
                        if len(piv)==top:
                            break
                    if len(piv)==top:
                        break
                assert ref is not None
            assert len(piv)<=top
            if len(piv)<top:
                exceptional.append(y)
            hist[len(piv)] += 1
        print("marks",(a,b),"additions",t-4,"deletions",t,"maximum rank",top,
              "half-bin refinements",slow,"exact rank histogram",sorted(hist.items()),
              "first exceptional horizontal targets",exceptional[:12],
              "elapsed",round(time.monotonic()-start,1),flush=True)
```

```python
from itertools import product
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def pathcount(A):
    def grow(v,avail,left):
        if left == 1:
            return (A[v]&avail).bit_count()
        return sum(grow(w,avail & ~A[v] & ~(1<<w),left-1)
                   for w in bits(A[v]&avail))
    return sum(grow(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))//2

def component(A,v,allowed):
    seen = frontier = (1<<v) & allowed
    while frontier:
        nb = 0
        for w in bits(frontier):
            nb |= A[w]
        frontier = nb & allowed & ~seen
        seen |= frontier
    return seen

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A = [(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
    for m in pins:
        A = add(A,m)
    n = len(A)
    ys = [m for m in range(1<<n) if (m&62)==40 and not pathcount(add(A,m))]
    ts = [m for m in range(1<<n) if (m&62)==16 and not pathcount(add(A,m))]
    print(name,'new boundary replies',len(ys),'new opposite vertices',len(ts))
    # R induces a square 4--5--y--t--4. From r, a robber can
    # pass or move to either neighbor in R. Test the same R for all moves.
    stats = Counter()
    best = None
    for y,t in product(ys,ts):
        H = add(add(A,y),t|(1<<n))
        R = (1<<4)|(1<<5)|(3<<n)
        closed = [a|(1<<i) for i,a in enumerate(H)]
        # A legal move from a safe state cannot land directly on r.
        if any(not (closed[r]&R&~closed[c])
               for r in bits(R) for c in range(n+2) if c!=r):
            continue
        stats['safe squares before P6 test'] += 1
        if pathcount(H):
            continue
        stats['P6-free safe squares'] += 1
        connected = component(H,0,(1<<(n+2))-1).bit_count()==n+2
        stats['connected'] += connected
        key = (not connected, sum(a.bit_count() for a in H),y,t)
        if best is None or key<best:
            best=key
    print('square counts',dict(stats),'best (disconnected,2e,y,t)',best,flush=True)
```

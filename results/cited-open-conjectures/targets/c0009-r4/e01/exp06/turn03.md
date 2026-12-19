```python
from itertools import product, accumulate, combinations
from functools import lru_cache, reduce
from operator import and_, or_
from time import monotonic

def cliques(sizes):
    rows = []
    end = 0
    for s in sizes:
        end += s
        rows.extend((1 << end) - (1 << (i+1)) for i in range(end-s, end))
    return rows

def bad(rows, r):
    col = [1]*len(rows)
    for i in reversed(range(len(rows))):
        row = 1
        bits = rows[i]
        while bits:
            bit = bits & -bits
            bits ^= bit
            j = bit.bit_length()-1
            L, H = col[j]+1, row+1
            if L > r or H > r:
                return True
            if row < L:
                row = L
            if col[j] < H:
                col[j] = H
    return False

def image(mask, rel):
    result = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        result |= rel[bit.bit_length()-1]
    return result

class Box:
    def __init__(self, items):
        cols = list(zip(*(z[1] for z in items)))
        self.lo = tuple(reduce(and_, c) for c in cols)
        self.hi = tuple(reduce(or_, c) for c in cols)
        self.n = len(items)
        self.band = items[0][0]
        if self.n > 1:
            def key(t):
                return t[0] if t[0] is not None else (1000,-1000)
            dim = max((0,1), key=lambda d:len({key(z)[d] for z in items}))
            items = sorted(items,key=lambda z:(key(z)[dim],key(z)[1-dim]))
            k = self.n//2
            self.children = (Box(items[:k]),Box(items[k:]))

@lru_cache(None)
def forest(p,q,b,r):
    full = (1 << q)-1
    base = cliques((p,q))
    choices = []
    for band in [None]+[(l,h) for l in range(1-p,q) for h in range(l,q)]:
        blue = []
        rows = base.copy()
        for x in range(p):
            lo,hi = (0,-1) if band is None else (max(0,x+band[0]),min(q-1,x+band[1]))
            bits = ((1 << (hi+1))-(1 << lo)) if lo <= hi else 0
            bits = bits if b == 3 else full ^ bits
            blue.append(bits)
            rows[x] |= (full ^ bits) << p
        if not bad(rows,r):
            choices.append((band,tuple(blue)))
    choices.sort(key=lambda z:sum(map(int.bit_count,z[1])))
    groups = []
    for z in choices:
        for g in groups:
            if all(not (x & ~y) for x,y in zip(g[0][1],z[1])):
                g.append(z)
                break
        else:
            groups.append([z])
    return tuple(map(Box,groups))

def sizes_of(b,r,n):
    if b == 1:
        if 1 <= n <= r:
            yield (n,)
    else:
        for x in range(max(1,n-(b-1)*r),min(r,n-b+1)+1):
            for tail in sizes_of(b-1,r,n-x):
                yield (x,)+tail

def find(b,r,n,deadline):
    nodes = 0
    for s in sorted(sizes_of(b,r,n),key=lambda s:(max(s)-min(s),s)):
        if monotonic() > deadline:
            raise TimeoutError
        start = (0,*accumulate(s))
        base = cliques(s)
        pools = [forest(p,q,b,r) for p,q in zip(s,s[1:])]
        def visit(boxes):
            nonlocal nodes
            nodes += 1
            if nodes % 512 == 0 and monotonic() > deadline:
                raise TimeoutError
            reach = boxes[0].lo
            for box in boxes[1:]:
                reach = tuple(image(m,box.lo) for m in reach)
            full = (1 << s[-1])-1
            if s[0]+s[-1] > r and all(m == full for m in reach):
                return None
            rows = base.copy()
            for x,m in enumerate(reach):
                rows[x] |= m << start[-2]
            for t,box in enumerate(boxes):
                full = (1 << s[t+1])-1
                for x,m in enumerate(box.hi):
                    rows[start[t]+x] |= (full ^ m) << start[t+1]
            if bad(rows,r):
                return None
            d = max(range(b-1),key=lambda d:boxes[d].n)
            if boxes[d].n == 1:
                return tuple(box.band for box in boxes)
            for child in boxes[d].children:
                ans = visit(boxes[:d]+(child,)+boxes[d+1:])
                if ans is not None:
                    return ans
        for boxes in product(*pools):
            ans = visit(boxes)
            if ans is not None:
                return (s,ans)
    return None

def certificate(b,r,w):
    s,bands = w
    start = (0,*accumulate(s))
    blocks = [range(i,j) for i,j in zip(start,start[1:])]
    n = start[-1]
    red = {e for block in blocks for e in combinations(block,2)}
    for t,band in enumerate(bands):
        for x,y in product(blocks[t],blocks[t+1]):
            offset = y-start[t+1]-(x-start[t])
            inside = band is not None and band[0] <= offset <= band[1]
            if inside == (b == 4):
                red.add((x,y))
    for seq in product(*blocks):
        if all(e not in red for e in zip(seq,seq[1:])):
            red.add((seq[0],seq[-1]))
    cycles = sum((seq[0],seq[-1]) not in red and all(e not in red for e in zip(seq,seq[1:]))
                 for seq in combinations(range(n),b))
    # Count by fixing just the starting extreme of the path in [i,j].
    L = [[int(i<=j) for j in range(n)] for i in range(n)]
    H = [row[:] for row in L]
    for k in range(2,r+2):
        A,B = [[[0]*n for _ in range(n)] for _ in range(2)]
        for i in range(n):
            for j in range(i+k-1,n):
                A[i][j] = sum(H[i+1][t] for t in range(i+1,j+1) if (i,t) in red)
                B[i][j] = sum(L[t][j-1] for t in range(i,j) if (t,j) in red)
        L,H = A,B
    counts = cycles,sum(row[-1] for row in L),sum(H[0])
    assert counts == (0,0,0), counts
    return counts

def sweep():
    deadline = monotonic()+265
    for r in range(2,25):
        for b in (3,4):
            forest.cache_clear()
            target = r*(2*b-1)//2
            if monotonic() >= deadline:
                print("Global time budget reached",flush=True)
                return
            try:
                w = find(b,r,target,min(deadline,monotonic()+12))
            except TimeoutError:
                print("INCOMPLETE at target", (r+1,b,target),flush=True)
                continue
            if w:
                print("COUNTEREXAMPLE",(r+1,b,target),w,
                      "cycle / identity / reflection counts",certificate(b,r,w),flush=True)
                return
            print("NO at target",(r+1,b,target),flush=True)
            if r > 12:
                continue
            # At (b-1)r split one red clique in two, retaining its red
            # cross edges. Deleting a block's last vertex can only remove
            # forced closing edges, so feasible orders have no gaps here.
            low,high = (b-1)*r,target
            witness = "split-clique baseline"
            try:
                while high-low > 1:
                    n = (high+low)//2
                    w = find(b,r,n,min(deadline,monotonic()+8))
                    if w is None:
                        high = n
                    else:
                        low,witness = n,w
                print("EXACT family capacity for cap,b",(r,b),low,
                      "deficit from conjectured order",target-low,"witness",witness,flush=True)
            except TimeoutError:
                print("capacity bracket",(r,b),low,high-1,flush=True)
sweep()
```

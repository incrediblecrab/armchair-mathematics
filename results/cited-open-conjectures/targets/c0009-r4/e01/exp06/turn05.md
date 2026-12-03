```python
from functools import lru_cache, reduce
from itertools import product, combinations, accumulate
from operator import and_
from time import monotonic

# Strengthen the four-block test: can the two end cliques alone already
# force a red path after imposing the three adjacent-pair constraints?
def clique_rows(sizes):
    out = []
    end = 0
    for p in sizes:
        end += p
        out.extend((1 << end)-(1 << (x+1)) for x in range(end-p,end))
    return out

def maximum(rows):
    col = [1]*len(rows)
    best = 1
    for i in reversed(range(len(rows))):
        row = 1
        m = rows[i]
        while m:
            bit = m & -m
            j = bit.bit_length()-1
            L,H = col[j]+1,row+1
            row = max(row,L)
            col[j] = max(col[j],H)
            best = max(best,L,H)
            m ^= bit
    return best

def interval(q,l,h):
    l,h = max(0,l),min(q-1,h)
    return (1 << (h+1))-(1 << l) if l <= h else 0

def blue(p,q,band):
    l,h = band
    return tuple(((1 << q)-1) ^ interval(q,x+l,x+h) for x in range(p))

@lru_cache(None)
def maximal_bands(p,q,r):
    # For inner cross edge (x,y), extend outwards by unit steps.
    # Each step raises the offset by one. The inward tail is either
    # the entire left suffix starting at x or right prefix ending at y.
    trigger = {d:q for d in range(1-p,q)}
    for x,y in product(range(p),range(q)):
        d = y-x
        t = r-p+x  # outer steps needed if the inward tail is on the left
        if t <= min(2*x,2*(q-1-y)+1):
            trigger[d] = min(trigger[d],d+t)
        t = r-y-1
        if t <= min(2*(q-1-y),2*x+1):
            trigger[d] = min(trigger[d],d+t)
    bands = {}
    for h in range(1-p,q):
        l = 1+max((d for d in trigger if trigger[d] <= h),default=-p)
        if l <= h:
            bands[l] = h
    return tuple(bands.items()) or ((0,-1),)

def check_formula():
    for r in range(2,10):
        for p,q in product(range(1,r+1),repeat=2):
            bands = maximal_bands(p,q,r)
            for l in range(1-p,q):
                for h in range(l,q):
                    rows = clique_rows((p,q))
                    for x in range(p):
                        rows[x] |= interval(q,x+l,x+h) << p
                    assert (maximum(rows) <= r) == any(L <= l <= h <= H for L,H in bands)
    print("Maximal-band formula agrees with endpoint DP for every adjacent pair through cap 9",flush=True)

class Box:
    def __init__(self,p,q,bands):
        self.size = len(bands)
        self.band = (min(l for l,h in bands),max(h for l,h in bands))
        self.rel = blue(p,q,self.band)
        self.qfull = (1 << q)-1
        self.q = q
        self.cache = {0:0}
        if self.size > 1:
            k = self.size//2
            self.children = (Box(p,q,bands[:k]),Box(p,q,bands[k:]))
    def image(self,m):
        if m not in self.cache:
            l,h = self.band
            x,X = (m & -m).bit_length()-1,m.bit_length()-1
            self.cache[m] = self.qfull ^ interval(self.q,X+l,x+h)
        return self.cache[m]

@lru_cache(None)
def root(p,q,r):
    return Box(p,q,maximal_bands(p,q,r))

@lru_cache(maxsize=32768)
def outer_bad(p,q,r,reach):
    full = (1 << q)-1
    if reach.count(full)+q > r or reduce(and_,reach).bit_count()+p > r:
        return True
    rows = clique_rows((p,q))
    for x,m in enumerate(reach):
        rows[x] |= m << p
    return maximum(rows) > r

def exact_counts(s,bands,a):
    n = sum(s)
    off = (0,*accumulate(s))
    blocks = [range(i,j) for i,j in zip(off,off[1:])]
    red = {e for block in blocks for e in combinations(block,2)}
    for t,(l,h) in enumerate(bands):
        for u,v in product(blocks[t],blocks[t+1]):
            if l <= v-off[t+1]-(u-off[t]) <= h:
                red.add((u,v))
    for seq in product(*blocks):
        if all(e not in red for e in zip(seq,seq[1:])):
            red.add((seq[0],seq[-1]))
    cycles = sum((seq[0],seq[-1]) not in red and all(e not in red for e in zip(seq,seq[1:]))
                 for seq in combinations(range(n),4))
    L = [[int(i<=j) for j in range(n)] for i in range(n)]
    H = [row[:] for row in L]
    for k in range(2,a+1):
        A,B = [[[0]*n for _ in range(n)] for _ in range(2)]
        for i in range(n):
            for j in range(i+k-1,n):
                A[i][j] = sum(H[i+1][t] for t in range(i+1,j+1) if (i,t) in red)
                B[i][j] = sum(L[t][j-1] for t in range(i,j) if (t,j) in red)
        L,H = A,B
    return cycles,sum(row[-1] for row in L),sum(H[0])

def test(r,n,deadline):
    nodes = 0
    sizes = 0
    # Full order reversal preserves the family; the reversed red offset
    # shifts by p-q on reversing an interface of sizes p,q.
    for p in range(max(1,n-3*r),r+1):
        for q in range(max(1,n-p-2*r),r+1):
            for u in range(max(1,n-p-q-r),r+1):
                v = n-p-q-u
                s = (p,q,u,v)
                if not 1 <= v <= r or s > s[::-1]:
                    continue
                sizes += 1
                def visit(boxes):
                    nonlocal nodes
                    nodes += 1
                    if nodes % 128 == 0 and monotonic() >= deadline:
                        raise TimeoutError
                    A,B,C = boxes
                    reach = tuple(C.image(B.image(m)) for m in A.rel)
                    if outer_bad(p,v,r,reach):
                        return None
                    d = max(range(3),key=lambda j:boxes[j].size)
                    if boxes[d].size == 1:
                        return tuple(box.band for box in boxes)
                    for child in boxes[d].children:
                        ans = visit(boxes[:d]+(child,)+boxes[d+1:])
                        if ans is not None:
                            return ans
                ans = visit((root(p,q,r),root(q,u,r),root(u,v,r)))
                if ans is not None:
                    rows = clique_rows(s)
                    off = (0,*accumulate(s))
                    for t,(l,h) in enumerate(ans):
                        for x in range(s[t]):
                            rows[off[t]+x] |= interval(s[t+1],x+l,x+h) << off[t+1]
                    A,B,C = (Box(i,j,(band,)) for i,j,band in zip(s,s[1:],ans))
                    for x,m in enumerate(A.rel):
                        rows[x] |= C.image(B.image(m)) << off[3]
                    M = maximum(rows)
                    print("Local obstruction alone insufficient", (r+1,4,n),
                          s,ans,"whole-graph red maximum",M,flush=True)
                    if M <= r:
                        cert = exact_counts(s,ans,r+1)
                        assert cert == (0,0,0)
                        print("COUNTEREXAMPLE cycle / red id / red reflected:",cert,flush=True)
                        return True
                    return False
    print("EXHAUSTED by adjacent and closing pairs alone",(r+1,4,n),
          "size orbits",sizes,"bound nodes",nodes,flush=True)
    return False

check_formula()
end = monotonic()+255
for r in (*range(18,25),*range(2,18)):
    root.cache_clear()
    outer_bad.cache_clear()
    if monotonic() >= end:
        break
    try:
        if test(r,7*r//2,min(end,monotonic()+12)):
            break
    except TimeoutError:
        print("Incomplete local-obstruction test",(r+1,4,7*r//2),flush=True)
```

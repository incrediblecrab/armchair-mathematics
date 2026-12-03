```python
from itertools import combinations_with_replacement as ms, product, groupby
from functools import lru_cache
import numpy as np
from time import monotonic

@lru_cache(None)
def parts(n,q):
    if n == 1:
        return ((0,),)
    return tuple(p+(a,) for p in parts(n-1,q)
                 for a in range(min(q,max(p)+2)))

@lru_cache(None)
def local(b, spare, left, right):
    # Possible distances between two new rows on a group of equal
    # retained columns. Label b denotes an unused symbol, not a fixed one.
    if not left:
        return 1
    a = left[0]
    ans = 0
    for j,z in enumerate(right):
        if j and z == right[j-1]:
            continue
        r = local(b,spare,left[1:],right[:j]+right[j+1:])
        if a == z:
            ans |= r
        if a != z or (a == z == b and spare >= 2):
            ans |= r << 1
    return ans

@lru_cache(None)
def table(b,spare,n):
    opts = list(ms(range(b+int(spare>0)),n))
    A = np.array([[local(b,spare,x,y) for y in opts] for x in opts],
                 dtype=np.uint32)
    return opts,A

def canon(p):
    dic = {}
    return tuple(dic.setdefault(a,len(dic)) for a in p)

def arena(d,q,c):
    # One contiguous fiber per fixed histogram of the c retained words.
    # Within it, compute every possible old/new Hamming distance exactly.
    base = parts(c,q)
    full = parts(c+1,q)
    ix = {p:i for i,p in enumerate(full)}
    states, fibers = [], []
    for h in ms(range(len(base)),d):
        D = np.array([[1]], dtype=np.uint32)
        blocks = []
        for i,g in groupby(h):
            n = sum(1 for _ in g)
            p = base[i]
            b = max(p)+1
            opts,A = table(b,min(2,q-b),n)
            blocks.append([tuple(ix[p+(a,)] for a in opt) for opt in opts])
            u,v = len(D),len(A)
            E = np.zeros((u,v,u,v), dtype=np.uint32)
            for e in range(n+1):
                E |= (D << e)[:,None,:,None] * ((A>>e)&1)[None,:,None,:]
            D = E.reshape(u*v,u*v)
        lo = len(states)
        states.extend(sum(row,()) for row in product(*blocks))
        hi = len(states)
        assert hi-lo == len(D)
        fibers.append((slice(lo,hi),D))
    ids = {x:i for i,x in enumerate(states)}
    assert len(ids)==len(states)
    swaps = []
    for z in range(c):
        perm = list(range(c+1))
        perm[-1],perm[z] = perm[z],perm[-1]
        t = [ix[canon(tuple(p[j] for j in perm))] for p in full]
        a = np.array([ids[tuple(sorted(t[i] for i in h))] for h in states])
        assert np.array_equal(a[a],np.arange(len(a)))
        swaps.append(a)
    hit = np.array([any(all(full[i][j]==full[i][-1] for i in h)
                        for j in range(c)) for h in states], dtype=bool)
    return fibers,swaps,hit

def solve(A,edge):
    fibers,swaps,hit = A
    mask = 1+sum(1<<s for s in edge)  # pass, as well as a graph edge
    adj = [(sl,(D&mask)!=0) for sl,D in fibers]
    def pre(X):
        Y = np.empty_like(X)
        for sl,E in adj:
            Y[sl] = np.any(E & X[sl], axis=1)
        return Y
    C = hit.copy()
    sizes = [int(C.sum())]
    first = None
    while True:
        bad = sum(not C[sl].all() for sl,_ in adj)
        if bad < len(adj) and first is None:
            first = len(sizes)-1
        X = hit | ~pre(~C)
        for a in reversed(swaps):
            X = pre(X[a])[a]
        assert np.all(~C | X)
        if np.array_equal(X,C):
            return first,tuple(sizes),len(C)-sizes[-1],bad,len(adj)
        C = X
        sizes.append(int(C.sum()))

# Primary: every P12-free parameter not already settled at k=6.
cases = set()
for s in (2,3):
    for q in (4,5,6):
        cases.add((3,q,(1,s)))
cases.update([(4,3,(1,2)),(4,3,(1,3)),(4,4,(1,3)),
              (5,2,(1,2)),(6,2,(1,3)),(5,2,(1,5)),(6,2,(1,5))])
# Also test all alphabets in low-dimensional strips, using q saturation:
# at c cops no single stage ever names more than c+2 words.
cases.update((d,q,(1,s)) for d in (3,4) for q in range(2,6)
             for s in range(2,d+1))
cases.update((4,q,(2,)) for q in range(3,6))
cases.update((6,q,(3,)) for q in range(3,6))
cases.update((5,2,(1,s)) for s in range(2,6))
cases.update((6,2,(1,s)) for s in range(2,7))
start = monotonic()
for c in (1,2,3,4):
    batches = {}
    for d,q,E in sorted(cases):
        qq = min(q,c+2)
        if c==4 and d>=5 and qq>2:
            continue
        batches.setdefault((d,qq),{}).setdefault(E,[]).append(q)
    for (d,qq), tests in sorted(batches.items()):
        A = arena(d,qq,c)
        for edge,qs in tests.items():
            first,layers,escape,bad,total = solve(A,edge)
            print("width",d,"q",qs,"distances",edge,"cops",c,"round",first,
                  "attractor",layers,"escape",escape,"bad setups",(bad,total),flush=True)
            if first is not None:
                for q in qs:
                    cases.remove((d,q,edge))
        del A
print("unsettled (width,q,distances)",sorted(cases),"seconds",round(monotonic()-start),flush=True)
```

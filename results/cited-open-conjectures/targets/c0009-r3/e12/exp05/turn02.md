```python
from itertools import product, combinations
from functools import cache, reduce
from operator import or_
from collections import defaultdict
import numpy as np

W = [w for k in range(1, 5) for w in product(range(4), repeat=k)]
n = len(W)
L = list(map(len, W))
D = 3
cost = [4-k for k in L]
short = [max(w) < 3 for w in W]
idx = {w:i for i,w in enumerate(W)}
rev = [idx[w[::-1]] for w in W]
I = {k:np.array([i for i in range(n) if L[i] == k]) for k in range(1,5)}
orders = ((0,4,1,3,2), (4,0,3,1,2))

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def ones(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z

# A cross-edge signature uses bit 4*i+j for source letter i, destination j.
X = np.full((n,4), -10, dtype=int)
for i,w in enumerate(W):
    X[i,:len(w)] = w
sig = []
for strict in (False, True):
    M = np.zeros((n,n), dtype=np.uint16)
    for i,j in product(range(4), repeat=2):
        x,y = X[:,i,None], X[None,:,j]
        M |= ((x >= y if strict else x > y) & (x >= 0) & (y >= 0)).astype(np.uint16) << (4*i+j)
    sig.append(M)

# Enumerate the required cross-edge masks directly from the two traversals.
# For three blocks the high 16 bits represent last -> first (the closing edge).
@cache
def terms(lengths, interior):
    blocks = [(h,i) for h,k in enumerate(lengths) for i in range(k)]
    T = set()
    for s in combinations(blocks,5):
        if len({h for h,i in s}) != len(lengths):
            continue
        for o in orders:
            mask = 0
            for u,v in zip(o,o[1:]):
                (h,i),(g,j) = s[u],s[v]
                if h == g:
                    continue
                if (g,h) == interior or (len(lengths) == 3 and (g,h) == (2,0)):
                    h,i,g,j = g,j,h,i
                if (h,g) == interior:
                    mask |= 1 << (4*i+j)
                elif len(lengths) == 3 and (h,g) == (2,0):
                    mask |= 1 << (16+4*i+j)
                else:
                    break
            else:
                T.add(mask)
    return tuple(m for m in T if not any(t != m and (m&t) == t for t in T))

A, pred, closing = [], [], []
for M in sig:
    safe = np.ones((n,n), dtype=bool)
    for k,l in product(range(1,5), repeat=2):
        ix = np.ix_(I[k], I[l])
        sub = M[ix]
        good = np.ones(sub.shape, dtype=bool)
        for mask in terms((k,l),(0,1)):
            good &= (sub & mask) != mask
        safe[ix] = good
    A.append(safe)
    pred.append([tuple(map(int,np.flatnonzero(row))) for row in safe.T])
    closing.append([bits(row) for row in safe[np.ix_(rev,rev)]])
assert int(A[0].sum()) == 27350

# walk(m,q)[d][v] is a bitset of starting words for a locally safe m-block
# interval ending in v, of total deficit d. q=-1 means no short packet.
@cache
def walk(m,q):
    out = [[0]*n for _ in range(D+1)]
    if m == 1:
        for i in range(n):
            if q != 0 or short[i]:
                out[cost[i]][i] = 1 << i
    else:
        prev = walk(m-1, q if q < m-1 else -1)
        memo = {}
        for v,P in enumerate(pred[int(q == m-2)]):
            if q == m-1 and not short[v]:
                continue
            if P not in memo:
                memo[P] = [reduce(or_, map(row.__getitem__, P), 0) for row in prev]
            for d in range(cost[v],D+1):
                out[d][v] = memo[P][d-cost[v]]
    return out

@cache
def groups(m,q,d):
    res = defaultdict(int)
    for u,sset in enumerate(walk(m,q)[d]):
        if sset:
            res[sset] |= 1 << u
    return tuple(res.items())

@cache
def bad_inner(side,strict,fixed,k,mask):
    v = (sig[strict][fixed,I[k]] if side == 0 else sig[strict][I[k],fixed])
    return sum(1 << int(i) for i in I[k][(v & mask) == mask])

@cache
def inner_ok(side,strict,fixed,lf,lt,c):
    # side 0: F,S,T with F->S; side 1: F,U,T with U->T.
    ok = bits(A[strict][fixed,:] if side == 0 else A[strict][:,fixed])
    for k in range(1,5):
        for m in terms((lf,k,lt), (side,side+1)):
            h = m >> 16
            if (c & h) == h:
                ok &= ~bad_inner(side,strict,fixed,k,m & 65535)
    return ok

def optimum(b,p):
    q = p-1 if 1 <= p <= b-2 else -1
    m = b-2
    close = int(p == b-1)
    for d,row in enumerate(walk(b,p)):
        for t,fs in enumerate(row):
            for f in ones(fs & closing[close][t]):
                c = int(sig[close][t,f])
                S = inner_ok(0,int(p == 0),f,L[f],L[t],c)
                if not S:
                    continue
                U = inner_ok(1,int(p == b-2),t,L[f],L[t],c)
                rem = d-cost[f]-cost[t]
                for ss,uu in groups(m,q,rem):
                    if not (ss & S and uu & U):
                        continue
                    s = next(ones(ss & S))
                    v = next(ones(uu & U))
                    inner = [v]
                    for j in range(m-1,0,-1):
                        rem -= cost[v]
                        prefix = walk(j,q if q < j else -1)
                        v = next(x for x in pred[int(q == j-1)][v]
                                 if prefix[rem][x] & (1 << s))
                        inner.append(v)
                    assert v == s and rem == cost[s]
                    return d, [W[h] for h in [f,*reversed(inner),t]]
    return None, None

def audit(words,p):
    b = len(words)
    sites = []
    circumference = 0
    for i,w in enumerate(words):
        sites.extend(circumference+s for s in w)
        circumference += 3 if i == p else 4
    N = len(sites)
    red = [[min(abs(x-y),circumference-abs(x-y)) <= 3 for y in sites] for x in sites]
    f = r = blue = 0
    for i,j,k,l,m in combinations(range(N),5):
        if red[i][m] and red[j][l]:
            f += red[j][m] and red[k][l]
            r += red[i][l] and red[j][k]
    for i in range(N):
        a = [int(j == i) for j in range(N)]
        for _ in range(b-1):
            a = [sum(a[h] for h in range(i,j) if not red[h][j]) for j in range(N)]
        blue += sum(a[j] for j in range(i+1,N) if not red[i][j])
    return f,r,blue

for b in range(7,15):
    result = []
    first = None
    for p in range(b):
        d,words = optimum(b,p)
        result.append(4*b-d if d is not None else f"<={4*b-D-1}")
        if words is not None and (first is None or d < first[0]):
            first = d,p,words
        if d is not None and d <= 2:
            cert = audit(words,p)
            print("TARGET",b,p,words,cert,flush=True)
            assert cert == (0,0,0)
            raise SystemExit
    print("b, target, optimum by short index:", b,4*b-2,result,flush=True)
    if first:
        d,p,words = first
        cert = audit(words,p)
        print("full-graph audit:",p,["".join(map(str,w)) for w in words],cert,flush=True)
        assert cert == (0,0,0)
```

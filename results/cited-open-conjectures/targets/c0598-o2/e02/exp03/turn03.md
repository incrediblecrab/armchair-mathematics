```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter
from itertools import product, combinations
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def setup(q):
    V = list(product(range(3), range(3), range(3), range(q)))
    I = {v:i for i,v in enumerate(V)}
    n = len(V)
    M = np.array([[I[(a+x)%3,(b+y)%3,(c+z+a*y)%3,(d+w)%q]
                   for x,y,z,w in V] for a,b,c,d in V], dtype=np.intp)
    inv = np.argmax(M == 0, axis=1)
    u = I[1,0,0,0]
    conj = M[M[u],inv[u]] if q == 2 else np.arange(n)
    blocks, used = [], {0}
    for i in range(1,n):
        if i not in used:
            b = {i,int(inv[i])}
            for _ in range(2):
                b |= {int(conj[j]) for j in b}
            assert not b & used
            blocks.append(frozenset(b))
            used |= b
    owner = {b:i for i,b in enumerate(blocks)}
    perms = set()
    for A,B,C,D,h,j in product(range(3),repeat=6):
        det = (A*D-B*C)%3
        if not det or (q == 2 and C):
            continue
        f = []
        for a,b,c,d in V:
            x,y = (A*a+B*b)%3,(C*a+D*b)%3
            f.append(I[x,y,(det*(c-2*a*b)+h*a+j*b+2*x*y)%3,d])
        f = np.array(f)
        assert np.array_equal(f[M],M[np.ix_(f,f)])
        perms.add(tuple(owner[frozenset(map(int,f[list(b)]))] for b in blocks))
    cols = [[sum(1 << int(M[g,s]) for s in b) for g in range(n)] for b in blocks]
    return M,inv,perms,cols

def connected(N):
    reached = frontier = 1
    while frontier:
        nb = 0
        for v in bits(frontier):
            nb |= N[v]
        frontier = nb & ~reached
        reached |= frontier
    return reached.bit_count() == len(N)

def witness(N, size, budget=None):
    class Limit(Exception):
        pass
    calls = 0
    def dfs(v, allowed, left):
        nonlocal calls
        calls += 1
        if budget is not None and calls > budget:
            raise Limit
        choices = N[v] & allowed
        if left == 1:
            return (v,(choices & -choices).bit_length()-1) if choices else None
        new = allowed & ~(N[v] | (1 << v))
        for w in bits(choices):
            tail = dfs(w,new,left-1)
            if tail is not None:
                return (v,)+tail
        return None
    try:
        path = dfs(0,(1 << len(N))-1,size-1)
    except Limit:
        return None
    if path:
        assert len(set(path)) == size and all(
            ((N[v] >> path[j]) & 1) == (j == i+1)
            for i,v in enumerate(path) for j in range(i+1,size))
    return path

def dominating_bound(N):
    n = len(N)
    closed = [x | (1 << i) for i,x in enumerate(N)]
    miss = ((1 << n)-1) ^ closed[0]
    for k in (3,4):
        if k * closed[0].bit_count() < n:
            continue
        for tail in combinations(range(1,n),k-1):
            rem = miss
            for v in tail:
                rem &= ~closed[v]
            if not rem:
                return (0,)+tail
    best = None
    for v in range(1,n):
        dom, rem = [0,v], miss & ~closed[v]
        while rem:
            w = max(range(n),key=lambda j:(rem & closed[j]).bit_count())
            dom.append(w)
            rem &= ~closed[w]
        if best is None or len(dom) < len(best):
            best = tuple(dom)
    return best

def two_cops(M, inv, N):
    n = len(N)
    S = list(bits(N[0] | 1))
    row = np.arange(n)[:,None]
    rel = M[inv]  # rel[x,y] = x^{-1}y
    A = np.zeros((n,n))
    B = np.zeros((n,n))
    A[row,M[:,S]] = 1         # right multiplication: legal cop moves
    B[row,M[S,:].T] = 1       # left multiplication: change of robber origin
    assert np.array_equal(A,A.T) and np.array_equal(B,B.T)
    captured = np.zeros((n,n),dtype=bool)
    captured[0,:] = captured[:,0] = True
    W = captured.copy()
    t = 0
    while True:
        t += 1
        P = W[row,M]  # coordinates (first cop, relative difference of cops)
        # When the robber moves, the relative difference does not change.
        all_replies_win = (B @ (~P) == 0)
        target = all_replies_win[row,rel] | captured
        # These products count pairs of legal cop moves; entries are
        # nonnegative integers <= 54^2, hence exactly representable.
        Y = (A @ target @ A) > 0
        assert np.all(Y | ~W)
        if t == 1:
            assert np.array_equal(Y,(A[:,0,None] + A[None,0,:]) > 0)
        good = np.flatnonzero(Y[row,M].all(axis=0))
        if len(good):
            return True,t,int(good[0])
        if np.array_equal(Y,W):
            return False,t-1,int((~W).sum())
        W = Y

for q in (1,2):
    M,inv,perms,cols = setup(q)
    n = len(M)
    seen, hist, certs = set(), Counter(), Counter()
    unresolved, tight = [], []
    for mask in range(1 << len(cols)):
        if mask in seen:
            continue
        ids = tuple(bits(mask))
        orb = {sum(1 << p[i] for i in ids) for p in perms}
        assert seen.isdisjoint(orb)
        seen |= orb
        w = len(orb)
        N = [sum(cols[i][g] for i in ids) for g in range(n)]
        if not connected(N):
            hist["disconnected"] += w
            continue
        p6 = witness(N,6)
        cls = "contains_P6" if p6 else "P6free"
        win,t,info = two_cops(M,inv,N)
        if win:
            # One cop loses on every noncomplete regular graph: from safety
            # r outside N[c], after c->x, c belongs to N[x] but not N[r],
            # so equal sizes give a reply in N[r] outside N[x].
            cn = "c1" if N[0].bit_count() == n-1 else "c2"
            hist[cls,cn] += w
            certs["all_k_by_two_cops"] += w
            continue
        hist[cls,"c>=3"] += w
        dom = dominating_bound(N)
        cover = 0
        for v in dom:
            cover |= N[v] | (1 << v)
        assert cover.bit_count() == n
        d = len(dom)
        # A dominating d-set plus an induced P_(d+2) covers EVERY k:
        # P_k-free then implies k>=d+3, hence c<=d<=k-3.
        if p6 and d <= 4:
            path = p6[:d+2]
        else:
            path = witness(N,d+2,None if d <= 4 else 20000)
        if path:
            certs["all_k_by_path_and_dom",d] += w
            if not p6 and d == 3:
                tight.append((mask,w,t,info,dom,path))
        else:
            unresolved.append((mask,w,d,cls))
    assert len(seen) == sum(hist.values()) == 1 << len(cols)
    print("order",n,"game/path counts",dict(hist))
    print("all-k certificates",dict(certs))
    print("tight k=6 representatives (mask,weight,last W growth,# evading ordered pairs,dom,path):",
          len(tight),tight[:3])
    print("unresolved (mask,weight,dom size,P6 status):",len(unresolved),unresolved[:100],flush=True)
```

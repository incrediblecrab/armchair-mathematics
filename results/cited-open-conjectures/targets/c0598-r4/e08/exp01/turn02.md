```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def extend(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i,a in enumerate(A)) + (m,)

H = tuple((1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6))
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    H = extend(H,m)

def connected(A):
    seen = 1
    while True:
        t = seen
        for i in bits(seen):
            t |= A[i]
        if t == seen:
            return t == (1 << len(A))-1
        seen = t

def has_p6(A):
    def dfs(i, avail, k):
        ns = A[i] & avail
        if k == 5:
            return bool(ns)
        return any(dfs(j, avail & ~ns, k+1) for j in bits(ns))
    U = (1 << len(A))-1
    return any(dfs(i,U ^ (1 << i),1) for i in range(len(A)))

def signature(A,S):
    return sum(((A[i] >> j) & 1) << b
               for b,(i,j) in enumerate(combinations(S,2)))

def legal_masks(A):
    n = len(A)
    bad = np.zeros(1 << n,bool)
    bad[0] = True
    cube = bad.reshape((2,)*n)
    for k in (4,5):
        rules = defaultdict(set)
        for p in permutations(range(4 if k == 4 else 6)):
            B = [0]*len(p)
            for i,j in zip(p,p[1:]):
                B[i] |= 1 << j
                B[j] |= 1 << i
            rules[signature(B,range(k))].add(1 << p[0] if k == 4 else B[5])
        for S in combinations(range(n),k):
            for m in rules.get(signature(A,S),()):
                sl = [slice(None)]*n
                for j,i in enumerate(S):
                    sl[n-1-i] = (m >> j) & 1
                cube[tuple(sl)] = True
    return list(map(int,np.flatnonzero(~bad)))

def game(A,h,k,early=False):
    n = len(A)
    U = (1 << h)-1
    N = tuple(a | (1 << i) for i,a in enumerate(A))
    cop = np.array(N,dtype=np.uint32)
    W = np.full((n,)*k,U,dtype=np.uint32)
    for j in range(k):
        shape = [1]*k
        shape[j] = n
        W &= ~cop.reshape(shape)
    if early and not W.all():
        return None
    moves = [list(bits(a)) for a in N]
    d = max(map(len,moves))
    J = np.array([s+[s[0]]*(d-len(s)) for s in moves],dtype=np.intp)
    tables = []
    for off in range(0,h,8):
        T = np.empty(1 << min(8,h-off),dtype=np.uint32)
        T[0] = 0
        for i in range(min(8,h-off)):
            b = 1 << i
            T[b:2*b] = T[:b] | np.uint32(N[i+off] & U)
        tables.append(T)
    tri = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    trace = []
    while True:
        vals = [int(z).bit_count() for z in W[tri]]
        trace.append(sum(vals))
        if not trace[-1]:
            break
        E = tables[0][W & 255]
        for j in range(1,len(tables)):
            E |= tables[j][(W >> (8*j)) & 255]
        for j in range(k):
            E = np.bitwise_and.reduce(np.take(E,J,axis=j),axis=j+1)
        V = E & W
        if np.array_equal(V,W):
            break
        if early and not V.all():
            return None
        W = V
    return trace, min(vals), max(vals)

U = (1 << 17)-1
bad = []
for m in legal_masks(H):
    result = game(extend(H,m),17,2,True)
    if result:
        bad.append(m)
        assert not has_p6(extend(extend(H,m),1 << 17))
        print("seed",m,"neighbors",list(bits(m)),"fold x onto",
              [i for i in range(17) if not m & ~(H[i] | (1<<i))],
              "fixed point",result,flush=True)
assert len(bad) == 6

@lru_cache(1024)
def restrict(S):
    inds = list(bits(S))
    return tuple(sum(((H[i] >> j) & 1) << b for b,j in enumerate(inds)) for i in inds)

def compress(m,S):
    return sum(((m >> j) & 1) << b for b,j in enumerate(bits(S)))

layer = {(U,m) for m in bad}
minimal = []
while layer:
    h = next(iter(layer))[0].bit_count()
    cand = defaultdict(list)
    for S,m in layer:
        for i in bits(S):
            S1 = S ^ (1 << i)
            m1 = m & S1
            if m1:
                cand[S1,m1].append((S,m))
    parents = set()
    nxt = set()
    for (S,m),pp in cand.items():
        A = restrict(S)
        if connected(A) and game(extend(A,compress(m,S)),len(A),2,True):
            nxt.add((S,m))
            parents.update(pp)
    minimal.extend(layer-parents)
    print("deletion level",h,"bad rooted pairs",len(layer),"tested children",len(cand),
          "minimal under single core-vertex deletion",len(layer-parents),flush=True)
    layer = nxt
print("smallest reachable deletion-minimal seeds (original vertex set, gateway set):",
      [(list(bits(S)),list(bits(m))) for S,m in sorted(minimal,key=lambda z:(z[0].bit_count(),z))[:4]],
      flush=True)

# Full graphs: H, t neighbors of v with specified H-masks, and v adjacent only to those t.
# Include zero masks, repetitions, and all edges among the t neighbors.
for t in range(1,4):
    totals = Counter()
    longest = None
    for masks in combinations_with_replacement([0]+bad,t):
        if not any(masks):
            continue
        ep = list(combinations(range(t),2))
        for e in range(1 << len(ep)):
            totals['tested'] += 1
            A = H
            for j,m in enumerate(masks):
                A = extend(A,m | sum(1 << (17+i) for b,(i,l) in enumerate(ep)
                                      if l == j and ((e >> b) & 1)))
            A = extend(A,((1 << t)-1) << 17)
            if has_p6(A):
                continue
            totals['P6-free'] += 1
            N = [a | (1 << i) for i,a in enumerate(A)]
            full = (1 << len(A))-1
            if any((N[i]|N[j]|N[l]) == full for i,j,l in combinations(range(len(A)),3)):
                totals['dominating triple'] += 1
                continue
            trace,lo,hi = game(A,len(A),3)
            totals['unrestricted robber win' if lo else 'nondominating three-cop win'] += 1
            if longest is None or len(trace) > len(longest[-1]):
                longest = (masks,e,trace)
            if lo:
                print("FULL COUNTEREXAMPLE",masks,e,trace,lo,hi,flush=True)
    print("rooted full graphs, neighbors of v =",t,dict(totals),
          "longest nondomination trace",longest,flush=True)
```

```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="gateway_pair_"))
lib = work / "gateway.py"
lib.write_text(r'''
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def components(A, mask):
    while mask:
        front = mask & -mask
        comp = front
        while front:
            nb = 0
            for i in bits(front):
                nb |= A[i]
            front = nb & mask & ~comp
            comp |= front
        yield comp
        mask ^= comp

def add(A, m):
    b = 1 << len(A)
    return [s | (b if m >> i & 1 else 0) for i,s in enumerate(A)] + [m]

def pathnum(A, k=6, first=False):
    full = (1 << len(A))-1
    def dfs(i, avail, left):
        if left == 1:
            return 1
        opts = A[i] & avail
        later = avail & ~A[i]
        total = 0
        for j in bits(opts):
            total += dfs(j, later, left-1)
            if first and total:
                break
        return total
    t = 0
    for i in range(len(A)):
        t += dfs(i, full ^ (1 << i), k)
        if first and t:
            return 1
    assert t % 2 == 0
    return t//2

def single_masks(A):
    # Forbid exactly the ways H+x+v can acquire a P6 using x.
    n = len(A)
    clauses = [list(range(1,n+1))]
    for k in (4,5):
        for S in combinations(range(n),k):
            mask = sum(1 << i for i in S)
            d = [(A[i] & mask).bit_count() for i in S]
            if max(d)>2 or sum(d) not in ((6,) if k==4 else (6,8)):
                continue
            cc = list(components(A,mask))
            ends = [[i for i in bits(c) if (A[i]&c).bit_count()<=1] for c in cc]
            if not all(ends):
                continue
            if len(cc)==1:
                patterns = [1<<i for i in ends[0]]
            elif k==5 and len(cc)==2:
                patterns = [(1<<i)|(1<<j) for i in ends[0] for j in ends[1]]
            else:
                continue
            for p in patterns:
                clauses.append([-(i+1) if p>>i&1 else i+1 for i in S])
    out = []
    with Solver(name="g3",bootstrap_with=clauses) as s:
        for model in s.enum_models():
            out.append(sum(1<<(i-1) for i in model if i>0))
    return sorted(out, key=lambda a:(a.bit_count(),a))

def game(G, h, k=2):
    # Labeled cop coordinates for separable universal quantification;
    # report statistics only on unordered placements including repetitions.
    n = len(G)
    H = (1<<h)-1
    closed = [s | (1<<i) for i,s in enumerate(G)]
    vec = np.array([s&H for s in closed],dtype=np.uint64)
    W = np.full((n,)*k,H,dtype=np.uint64)
    for axis in range(k):
        shape = [1]*k
        shape[axis] = n
        W &= ~vec.reshape(shape)
    tab = []
    for base in range(0,h,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m & -m).bit_length()-1
            t[m] = t[m&(m-1)] | (closed[j]&H if j<h else 0)
        tab.append(np.array(t,dtype=np.uint64))
    ns = [list(bits(s)) for s in closed]
    width = max(map(len,ns))
    moves = np.array([q+[i]*(width-len(q)) for i,q in enumerate(ns)])
    ind = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        rows = [int(x).bit_count() for x in W[ind]]
        hist.append((sum(rows),len(rows)-rows.count(0),min(rows)))
        R = np.zeros_like(W)
        for j,t in enumerate(tab):
            R |= t[((W>>(8*j))&255).astype(np.intp)]
        for axis in range(k):
            R = np.bitwise_and.reduce(np.take(R,moves,axis=axis),axis=axis+1)
        R &= W
        if np.array_equal(R,W):
            return W,hist
        W = R

def rooted(A, x, y):
    n = len(A)
    return add(add(add(A,x),y),(1<<n)|(1<<(n+1)))

def analyze(A, name):
    n = len(A)
    full = (1<<n)-1
    assert len(list(components(A,full)))==1 and not pathnum(A,first=True)
    masks = single_masks(A)
    # A mobile cop at a gateway and one in H cannot already dominate H.
    pool = [m for m in masks if all((full & ~(m|s|(1<<i))) for i,s in enumerate(A))]
    cnt = Counter()
    wins,loss = [],set()
    def hard(m):
        if m in loss:
            return True
        if any(m&w==w for w in wins):
            return False
        # A leaf v adds no power to a lone gateway: a mobile on v
        # can instead pass on the gateway, then imitate its next move.
        if game(add(A,m),n)[1][-1][1]:
            loss.add(m)
            return True
        wins.append(m)
        return False
    witnesses = []
    cache = {}
    for i,x in enumerate(pool):
        for y in pool[:i]:
            X,Y = x & ~y,y & ~x
            if not X or not Y:
                continue
            cnt["incomparable"] += 1
            U = full & ~(x|y)
            if not U:  # x and y together dominate H
                continue
            if U not in cache:
                mixed = 0
                for c in components(A,U):
                    for p in bits(full ^ U):
                        if 0 < (A[p]&c) < c:
                            mixed |= 1<<p
                cache[U] = mixed
            if cache[U] & (X|Y):
                continue
            cnt["uniform_both_ways"] += 1
            if not hard(y) or not hard(x):
                continue
            cnt["both_single_hard"] += 1
            G = rooted(A,x,y)
            if pathnum(G,first=True):
                continue
            cnt["joint_P6_free"] += 1
            W,hist = game(G,n)
            if not hist[-1][1]:
                continue
            cnt["guarded_seed"] += 1
            D = sum(c for c in components(A,full^x) if c&Y)
            relevant = int(W[n,n])&D
            if x.bit_count()==y.bit_count():
                E = sum(c for c in components(A,full^y) if c&X)
                other = int(W[n+1,n+1])&E
            else:
                other = 0
            if relevant or other:
                cnt["touched_surviving_D"] += 1
            if len(witnesses)<2 or (relevant or other) and not any(w[2] for w in witnesses):
                _,three = game(G,len(G),3)
                witnesses.append((x,y,relevant or other,hist,three,pathnum(G)))
    print(name, "n",n,"legal",len(masks),"not_pair_dominated",len(pool),
          dict(cnt),"witnesses",witnesses,flush=True)

def edgecore(F):
    return [sum(1<<j for j,f in enumerate(F) if set(e).isdisjoint(f)) for e in F]
''')
print("Reusable library:",lib,flush=True)
exec(compile(lib.read_text(),str(lib),"exec"))
from itertools import permutations

# Every edge-disjointness core of a simple six-vertex F with >=12
# edges, up to permutations of the underlying six vertices.
E = list(combinations(range(6),2))
P = list(permutations(range(6)))
seen = set()
for t in range(3,-1,-1):
    for missing in combinations(E,t):
        if missing in seen:
            continue
        seen.update(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in missing)) for p in P)
        F = [e for e in E if e not in missing]
        analyze(edgecore(F),("K6-minus",missing))
```

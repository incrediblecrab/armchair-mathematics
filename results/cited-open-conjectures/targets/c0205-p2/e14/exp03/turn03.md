```python
from collections import Counter
from itertools import combinations, permutations
import numpy as np

P, Q = (11,20,21,20,11), (11,11,22,11,20)
sizes = (1,1,1,2,3,1,1,1,2,4)
bag = [i for i,w in enumerate(sizes) for _ in range(w)]
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def transpose(A):
    return [mask(i for i,row in enumerate(A) if row >> j & 1) for j in range(len(A))]
def reach(A,u,live):
    seen = todo = 1 << u
    while todo:
        z = todo & -todo
        todo ^= z
        new = A[z.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

A = [mask(v for v,j in enumerate(bag)
          if (i<5<=j and P[i]>>(j-5)&1) or (j<5<=i and Q[j]>>(i-5)&1))
     for i in bag]
T = transpose(A)
n = len(A)
D = tuple(i for i in range(n) if A[i].bit_count()==T[i].bit_count()==4)
full = (1<<n)-1
triples = [mask(s) for s in combinations(range(n),3)]
print("seed rows, defects:",A,D)
print("seed (out,in):",sorted(Counter((a.bit_count(),b.bit_count()) for a,b in zip(A,T)).items()))

def certify(A, verbose):
    A = list(A)
    m = len(A)
    V = (1<<m)-1
    rev = transpose(A)
    assert m >= 5 and not any(row>>i&1 for i,row in enumerate(A))
    sets = [mask(s) for t in range(4) for s in combinations(range(m),t)]
    for s in sets:
        live = V^s
        u = next(bits(live))
        assert reach(A,u,live)==reach(rev,u,live)==live
    witnesses = []
    for u,row in enumerate(A):
        for v in bits(row):
            A[u] = row^(1<<v)
            uv = (1<<u)|(1<<v)
            s = next(s for s in sets if not s&uv and not reach(A,u,V^s)>>v&1)
            witnesses.append((u,v,s))
            A[u] = row
    if verbose:
        assert all(max(A[i].bit_count(),rev[i].bit_count())>4 for i in range(m))
        print("COUNTEREXAMPLE k=4; row masks:",A)
        print("arc witnesses (tail,head,deleted vertex mask):",witnesses)
    return len(sets),len(witnesses)
print("seed deletion sets passed / arcs witnessed:",certify(A,False))

# Defects having the same two open neighborhoods are interchangeable by
# simultaneous row/column permutations, including after adjoining I.
types = {v:(A[v],T[v]) for v in D}
keys = sorted(set(types.values()))
kind = {v:keys.index(types[v]) for v in D}
print("defect twin classes:",[[v for v in D if kind[v]==i] for i in range(len(keys))])

splits, repairs = {}, {}
sw, rw = Counter(), Counter()
for X in combinations(D,4):
    Y = tuple(v for v in D if v not in X)
    sk = tuple(sorted(kind[v] for v in X))
    splits[sk] = X,Y
    sw[sk] += 1
    for ys in permutations(Y):
        E = tuple(zip(X,ys))
        if any(A[u]>>v&1 for u,v in E):
            continue
        rk = tuple(sorted((kind[u],kind[v]) for u,v in E))
        repairs[rk] = E
        rw[rk] += 1
assert sum(sw.values())==70
print("port orbits / absent matching orbits / labelled absent matchings:",
      len(sw),len(rw),sum(rw.values()))

port = Counter()
for sk,(X,Y) in splits.items():
    y = mask(Y)
    F = [row | (y if i in X else 0) for i,row in enumerate(A)]
    kept = 0
    for u,row in enumerate(A):
        for v in bits(row):
            uv = (1<<u)|(1<<v)
            F[u] = (row^(1<<v)) | (y if u in X else 0)
            kept += any(not reach(F,u,full^s)>>v&1 for s in triples if not s&uv)
            F[u] = row | (y if u in X else 0)
    port[kept] += sw[sk]
    if kept==sum(row.bit_count() for row in A):
        J = A[:] + [row<<n for row in A]
        for u,v in zip(X,Y):
            J[u] |= 1<<(n+v)
            J[n+u] |= 1<<v
        print("join split and direct certificate sizes:",X,Y,certify(J,True))
print("old arcs retaining a witness -> labelled port splits:",sorted(port.items()))

# For each nonempty U of size <=13 compute N(U) and the columns
# occurring exactly once. A tight U witnesses precisely its entries
# whose column occurs once. This includes the case |U|=13.
subs = np.arange(1<<n,dtype=np.uint32)
pc = np.array([i.bit_count() for i in range(1<<n)],dtype=np.uint8)
use = (pc>0)&(pc<=n-4)
def expansion(B):
    N = np.empty(1<<n,dtype=np.uint32)
    once = np.empty_like(N)
    once[0] = N[0] = 0
    for u,row in enumerate(B):
        t = 1<<u
        N[t:2*t] = N[:t] | row
        once[t:2*t] = (once[:t] & (full^row)) | (row & ~N[:t])
    delta = pc[N].astype(np.int16)-pc
    if np.any(use & (delta<4)):
        return None
    tight = use & (delta==4)
    U, one = subs[tight],once[tight]
    return [row & ~int(np.bitwise_or.reduce(one[(U>>u&1)!=0],initial=0))
            for u,row in enumerate(B)]

def match(B,R,C,must):
    owner = [-1]*n
    fixed = 0
    for u,f in enumerate(must):
        if not f:
            continue
        if f.bit_count()!=1 or f&fixed or not (R>>u&1 or f&C):
            return None
        owner[next(bits(f))] = u
        fixed |= f
    allowed = [row & ~fixed & (full if R>>u&1 else C) for u,row in enumerate(B)]
    def augment(u,seen):
        for v in bits(allowed[u]):
            if v in seen:
                continue
            seen.add(v)
            if owner[v]<0 or augment(owner[v],seen):
                owner[v] = u
                return True
        return False
    for u in sorted((u for u in range(n) if not must[u]),key=lambda u:allowed[u].bit_count()):
        if not augment(u,set()):
            return None
    assert sorted(owner)==list(range(n))
    return owner

counts = [Counter(),Counter()]
bad_hist = [Counter(),Counter()]
printed = False
for rk,E in repairs.items():
    w = rw[rk]
    B0 = [row | (1<<u) for u,row in enumerate(A)]
    for u,v in E:
        B0[u] |= 1<<v
    # After d deletions each shore has at most |B0|-d-5n high
    # endpoints. At least n in total are needed by any allowed matching.
    size = sum(row.bit_count() for row in B0)
    assert size==95 and 2*(size-2-5*n)<n
    C0 = transpose(B0)
    choices = [None] + [(u,v) for u,row in enumerate(B0) if row.bit_count()>5
                        for v in bits(row) if C0[v].bit_count()>5]
    for e in choices:
        d = int(e is not None)
        B = B0[:]
        if e is not None:
            u,v = e
            B[u] ^= 1<<v
        Cb = transpose(B)
        R = mask(i for i,row in enumerate(B) if row.bit_count()>5)
        C = mask(j for j,col in enumerate(Cb) if col.bit_count()>5)
        surplus = R.bit_count()+C.bit_count()-n
        c = counts[d]
        c["min_degree_5"] += w
        if surplus<0:
            continue
        c["enough_high"] += w
        bad = expansion(B)
        if bad is None:
            continue
        c["expansion"] += w
        nb = sum(f.bit_count() for f in bad)
        assert all(not f or ((R>>u&1) and not f&~C) for u,f in enumerate(bad))
        bad_hist[d][surplus,nb] += w
        if match(B,R,C,[0]*n) is not None:
            c["has_low_low_free_matching"] += w
        owner = match(B,R,C,bad)
        if owner is not None:
            c["compatible"] += w
            if not printed:
                H = [mask(owner[j] for j in bits(row))^(1<<u) for u,row in enumerate(B)]
                print("repair additions, deletion, column owners:",E,e,owner)
                print("direct certificate sizes:",certify(H,True))
                printed = True
for d in range(2):
    print("deletions",d,"labelled counts",dict(counts[d]))
    print("(high-high matching slots, forced entries) -> labelled count:",sorted(bad_hist[d].items()))
```

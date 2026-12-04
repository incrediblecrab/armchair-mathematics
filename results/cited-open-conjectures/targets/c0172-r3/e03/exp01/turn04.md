```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
from pysat.solvers import Solver

# All order-16 joins of two arbitrary ten-vertex simple-boundary disks
# along four consecutive boundary vertices. The second disk is reflected.
@lru_cache(None)
def disks(m,t):
    if m == 2:
        return ((),) if t == 0 else ()
    out = []
    for q in range(1,m-1):
        for j in range(t+1):
            L = tuple(range(q+1)) + tuple(range(m,m+j))
            R = tuple(range(q,m)) + tuple(range(m+j,m+t))
            for a in disks(q+1,j):
                fa = tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    out.append(((0,q,m-1),) + fa + tuple(tuple(R[v] for v in f) for f in b))
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                out.append(((0,m-1,m),) + a)
    return tuple(out)

def adjacency(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z ^ (1<<v)
    return N

words = [w for w in product(range(4),repeat=4)
         if w[0]==0 and all(w[i]<=1+max(w[:i]) for i in range(1,4))]
assert len(words)==15
private = np.array(list(product(range(4),repeat=6)),dtype=np.uint8)
private_bits = np.left_shift(np.uint8(1),private)
M = np.zeros((64,4096),dtype=np.uint8)
for s in range(1,64):
    b = s & -s
    M[s] = M[s^b] | private_bits[:,b.bit_length()-1]
pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
univ = (1<<4096)-1

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

@lru_cache(None)
def valid(private_set,known,need):
    return pack(pc[M[private_set] | known]>=need)

@lru_cache(None)
def axis(private_set,known,anchor):
    # For each of the 4096 off-path assignments the exact neighborhood
    # mask is z. Compress only by equivalence for the eventual union test.
    z = M[private_set] | known
    base = 1<<anchor
    assert (known & base) != 0
    sat = pack(pc[z]>=3)
    singleton = pack(z==base)
    pair = [pack(z==(base | (1<<k))) for k in range(4) if k!=anchor]
    return (sat, *(sat|x for x in pair), singleton, *(singleton|x for x in pair))

OK = []
AX = []
for w in words:
    known = [0]*16
    for s in range(1,16):
        b = s & -s
        known[s] = known[s^b] | (1<<w[b.bit_length()-1])
    OK.append(tuple(valid(s>>4,known[s&15],min(3,s.bit_count())) for s in range(1024)))
    AX.append(tuple(tuple(axis(s>>4,known[s&15],w[h]) if s&(1<<h) else None
                          for s in range(1024)) for h in (1,0,1,2)))

# Store a lossless join signature as a downward-closed set: the singleton
# mask is bottom, three different two-color masks are incomparable, and
# any mask of size >=3 is top. These five classes suffice because every
# joined vertex has degree >=3 in every eligible pair.
weights = (1,5,25,125)
width = 625
stride = width+1
unit = (1<<width)-1
ideal = [0]*width
for state in product(range(5),repeat=4):
    row = sum(s*h for s,h in zip(state,weights))
    vals = [range(5) if s==4 else (0,s) if s else (0,) for s in state]
    ideal[row] = sum(1<<sum(s*h for s,h in zip(z,weights)) for z in product(*vals))

def project(S,axes):
    if S & axes[0][0] & axes[1][0] & axes[2][0] & axes[3][0]:
        return unit
    ans = 0
    while S:
        witness = dominated = S
        row = 0
        for h,a in zip(weights,axes):
            if (r := witness & a[0]):
                witness = r
                row += 4*h
            elif (r := witness & a[1]):
                witness = r
                row += h
                dominated &= a[5]
            elif (r := witness & a[2]):
                witness = r
                row += 2*h
                dominated &= a[6]
            elif (r := witness & a[3]):
                witness = r
                row += 3*h
                dominated &= a[7]
            else:
                dominated &= a[4]
        assert dominated
        S ^= dominated
        ans |= ideal[row]
    return ans

def signature(N):
    n0,n1,n2,n3,*off = N
    off.sort(key=int.bit_count)
    sig = 0
    for ok,ax in zip(OK,AX):
        S = univ
        for n in off:
            S &= ok[n]
            if not S:
                break
        sig <<= stride
        if S:
            sig |= project(S,(ax[0][n0],ax[1][n1],ax[2][n2],ax[3][n3]))
    return sig

low = sum(unit<<(i*stride) for i in range(15))
high = sum(1<<(width+i*stride) for i in range(15))
slice0 = [sum(1<<j for j in range(width) if (j//h)%5==0) *
          sum(1<<(i*stride) for i in range(15)) for h in weights]

def opposite(sig):
    for h,mask in zip(weights,slice0):
        u,a,b,c,s = [(sig>>(j*h))&mask for j in range(5)]
        sig = (s | ((b|c|s)<<h) | ((a|c|s)<<(2*h)) |
               ((a|b|s)<<(3*h)) | ((u|a|b|c|s)<<(4*h)))
    return sig

def independent(a,b):
    lab = lambda v:v if v<4 else v+6
    F = a + tuple(tuple(lab(v) for v in f) for f in b)
    N = adjacency(F,16)
    mult = Counter(e for f in F for e in combinations(sorted(f),2))
    assert set(mult.values())=={1,2} and 16-len(mult)+len(F)==1
    import networkx as nx
    g = nx.Graph(list(mult))
    rim = nx.Graph([e for e,d in mult.items() if d==1])
    assert nx.check_planarity(g)[0] and nx.is_biconnected(g)
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    x = lambda v,k:1+4*v+k
    with Solver(name='g3') as sol:
        for v in range(16):
            sol.add_clause([x(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-x(v,j),-x(v,k)])
            for T in combinations(range(4),min(3,N[v].bit_count())-1):
                sol.add_clause([x(u,k) for u in range(16) if N[v]&(1<<u)
                                for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_valid_colorings=0,bounded_faces=F)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if x(v,k) in model) for v in range(16)]
        seen = [len({c[u] for u in range(16) if N[v]&(1<<u)}) for v in range(16)]
        assert all(t>=min(3,n.bit_count()) for t,n in zip(seen,N))
        return dict(coloring=''.join(map(str,c)),neighbor_color_counts=seen,deficit=0)

# Minimize over actual disks, separately for each set of seam chords.
# Replacing either side by one with a larger signature cannot remove a join.
basis = defaultdict(list)
counts = Counter()
for m in range(10,3,-1):
    Fs = disks(m,10-m)
    for F in Fs:
        N = adjacency(F,10)
        chord = sum(1<<k for k,(i,j) in enumerate(((0,2),(0,3),(1,3))) if N[i]&(1<<j))
        counts[chord] += 1
        sig = signature(N)
        group = basis[chord]
        if any((s & sig)==s for s,_ in group):
            continue
        group[:] = [(s,f) for s,f in group if (s & sig)!=sig]
        group.append((sig,F))
    reps = [(ch,s,opposite(s),F) for ch,group in basis.items() for s,F in group]
    minimum = 16
    checked = 0
    for i,(ch,s,_,F) in enumerate(reps):
        for k in range(i+1):
            dh,_,d,G = reps[k]
            if ch & dh:
                continue
            checked += 1
            q = (((s & d)+low)&high).bit_count()
            if q<minimum:
                minimum,example = q,(F,G)
                if q==0:
                    print("EMPTY JOIN",F,G,independent(F,G),flush=True)
                    raise SystemExit
    pairs = sum(a*b if h<j else a*(a+1)//2 for h,a in counts.items()
                for j,b in counts.items() if h<=j and not h&j)
    print(dict(min_rim=m,new_disks=len(Fs),cumulative_disks=sum(counts.values()),
               minimal_signatures=len(reps),eligible_minimal_joins=checked,
               eligible_unordered_aligned_pairs=pairs,min_feasible_seam_types=minimum),
          flush=True)
print("tight example sides (identity along 0,1,2,3):",example,
      "independent check:",independent(*example),flush=True)
```

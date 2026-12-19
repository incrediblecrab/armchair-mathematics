```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np

# Exhaust 10+11 along five vertices, order 16. For each 11-side, maintain
# a bitset of ALL eligible 10-sides not yet certified by a matching row.
start = monotonic()
def generate(m,t):
    if m == 2:
        if not t:
            yield ()
        return
    for q in range(1,m-1):
        for j in range(t+1):
            L = (*range(q+1), *range(m,m+j))
            R = (*range(q,m), *range(m+j,m+t))
            for a in disks(q+1,j):
                fa = ((0,q,m-1),) + tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    yield fa + tuple(tuple(R[v] for v in f) for f in b)
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                yield ((0,m-1,m),) + a

@lru_cache(None)
def small(m,t):
    return tuple(generate(m,t))

def disks(m,t):
    return small(m,t) if m+t<=9 else generate(m,t)

def adj(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z^(1<<v)
    return N

def normalized(N):
    return (*N[:5], *sorted(N[5:],key=int.bit_count))

chords = [(i,j) for i,j in combinations(range(5),2) if j>i+1]
def chord(N):
    return sum(1<<k for k,(i,j) in enumerate(chords) if N[i]&(1<<j))

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

words = [w for w in product(range(4),repeat=5) if w[0]==0 and
         all(w[i]<=1+max(w[:i]) for i in range(1,5))]
words.sort(key=lambda w:(sum(w[i]==w[i+1] for i in range(4)),
                         sum(w[i]==w[i+2] for i in range(3)), -len(set(w)),w))
assert len(words)==51
pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
H = (1,5,25,125,625)
unit = (1<<3125)-1
ideal = [0]*3125
for row in product(range(5),repeat=5):
    down = [range(5) if t==4 else (0,t) if t else (0,) for t in row]
    ideal[sum(a*b for a,b in zip(row,H))] = sum(
        1<<sum(a*b for a,b in zip(s,H)) for s in product(*down))
slice0 = [sum(1<<j for j in range(3125) if (j//h)%5==0) for h in H]
def opposite(s):
    for h,mask in zip(H,slice0):
        u,a,b,c,z = [(s>>(i*h))&mask for i in range(5)]
        s = z | ((b|c|z)<<h) | ((a|c|z)<<(2*h)) | ((a|b|z)<<(3*h)) | ((u|a|b|c|z)<<(4*h))
    return s

def engine(n):
    k = n-5
    I = np.arange(4**k,dtype=np.uint32)
    M = np.zeros((1<<k,len(I)),dtype=np.uint8)
    for s in range(1,1<<k):
        b = s&-s
        M[s] = M[s^b] | np.left_shift(np.uint8(1),((I>>(2*(b.bit_length()-1)))&3).astype(np.uint8))
    U = (1<<len(I))-1
    @lru_cache(None)
    def good(s,g,r):
        return pack(pc[M[s]|g]>=r)
    @lru_cache(None)
    def axis(s,g,c):
        z = M[s]|g
        hi = pack(pc[z]>=3)
        lo = pack(z==(1<<c))
        mid = [pack(z==((1<<c)|(1<<j))) for j in range(4) if j!=c]
        return (hi,*(hi|a for a in mid),lo,*(lo|a for a in mid))
    @lru_cache(None)
    def forword(w):
        known = [0]*32
        for s in range(1,32):
            b = s&-s
            known[s] = known[s^b] | (1<<w[b.bit_length()-1])
        ok = [good(s>>5,known[s&31],min(3,s.bit_count())) for s in range(1<<n)]
        axes = [[axis(s>>5,known[s&31],w[h]) if s&(1<<h) else None for s in range(1<<n)]
                for h in (1,0,1,2,3)]
        ax0,ax1,ax2,ax3,ax4 = axes
        def signature(N):
            S = U
            for v in N[5:]:
                S &= ok[v]
                if not S:
                    return 0
            axes = ax0[N[0]],ax1[N[1]],ax2[N[2]],ax3[N[3]],ax4[N[4]]
            if S & axes[0][0] & axes[1][0] & axes[2][0] & axes[3][0] & axes[4][0]:
                return unit
            rows = 0
            while S:
                W = D = S
                idx = 0
                for h,ax in zip(H,axes):
                    if (v := W&ax[0]):
                        W = v
                        idx += 4*h
                    elif (v := W&ax[1]):
                        W = v
                        D &= ax[5]
                        idx += h
                    elif (v := W&ax[2]):
                        W = v
                        D &= ax[6]
                        idx += 2*h
                    elif (v := W&ax[3]):
                        W = v
                        D &= ax[7]
                        idx += 3*h
                    else:
                        D &= ax[4]
                assert D
                rows |= ideal[idx]
                S ^= D
            return rows
        return signature
    return forword

# Same-index path vertices are already in glued coordinates: reflect side B.
def independent(F,G):
    from pysat.solvers import Solver
    import networkx as nx
    G = tuple(tuple(v if v<5 else v+5 for v in f) for f in G)
    faces = F+G
    N = adj(faces,16)
    mult = Counter(e for f in faces for e in combinations(sorted(f),2))
    g = nx.Graph(list(mult))
    rim = nx.Graph([e for e,d in mult.items() if d==1])
    assert set(mult.values())=={1,2} and 16-len(mult)+len(faces)==1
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
            return dict(unrestricted_valid_colorings=0,bounded_faces=faces)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if x(v,k) in model) for v in range(16)]
        seen = [len({c[u] for u in range(16) if N[v]&(1<<u)}) for v in range(16)]
        assert all(t>=min(3,d.bit_count()) for t,d in zip(seen,N))
        return dict(coloring=''.join(map(str,c)),neighbor_color_counts=seen,deficit=0)

Ns = []
cs = []
for m in range(5,11):
    for F in disks(m,10-m):
        N = adj(F,10)
        Ns.append(normalized(N))
        cs.append(chord(N))
cs = np.array(cs,dtype=np.uint8)
allowed = [pack((cs&k)==0) for k in range(64)]
amount = [a.bit_count() for a in allowed]
assert len(Ns)==78303
def smallfaces(i):
    for m in range(5,11):
        for F in disks(m,10-m):
            if not i:
                return F
            i -= 1
    raise IndexError

smallengine,largeengine = engine(10),engine(11)
@lru_cache(None)
def lookup(i):
    # All small-side indices sharing a one-word interface are queried together.
    f = smallengine(words[i])
    ids = {}
    groups = np.fromiter((ids.setdefault(f(N),len(ids)) for N in Ns),np.int32,len(Ns))
    indexed = [(opposite(s),pack(groups==j)) for s,j in ids.items() if s]
    large = largeengine(words[i])
    @lru_cache(384)
    def accepted(sig):
        out = 0
        if sig:
            for d,idx in indexed:
                if d&sig:
                    out |= idx
        return out
    return large,accepted

print("10-vertex marked sides",len(Ns),flush=True)
look = []
passed = seen = excluded = maxwords = 0
hard = None
stop = False
for m in range(11,4,-1):
    subtotal = 0
    for G in disks(m,11-m):
        if subtotal%128==0 and monotonic()-start>252:
            stop = True
            break
        N = normalized(adj(G,11))
        ch = chord(N)
        left = allowed[ch]
        for i in range(len(words)):
            if i==len(look):
                look.append(lookup(i))
            profile,candidates = look[i]
            last = left
            left &= ~candidates(profile(N))
            if not left:
                break
        if left:
            k = (left&-left).bit_length()-1
            F = smallfaces(k)
            print("EMPTY JOIN",F,G,independent(F,G),flush=True)
            raise SystemExit
        if i+1>maxwords:
            maxwords = i+1
            hard = ((last&-last).bit_length()-1,G)
        passed += amount[ch]
        excluded += len(Ns)-amount[ch]
        subtotal += 1
        seen += 1
    print(dict(rim=m,complete=not stop,new_large_sides=subtotal,large_sides=seen,
               eligible_pairs_passed=passed,common_chord_exclusions=excluded,
               max_words_examined=maxwords,secs=round(monotonic()-start,1)),flush=True)
    if stop:
        break
F,G = smallfaces(hard[0]),hard[1]
A,B = normalized(adj(F,10)),normalized(adj(G,11))
support = [''.join(map(str,w)) for w in words
           if smallengine(w)(A)&opposite(largeengine(w)(B))]
assert support and maxwords==words.index(tuple(map(int,support[0])))+1
print(dict(example_sides=(F,G),example_feasible_seam_types=support,
           independent=independent(F,G)),flush=True)
```

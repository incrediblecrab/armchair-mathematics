```python
from itertools import combinations
from math import comb
from time import monotonic
from collections import Counter
import random
import numpy as np
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
rng = random.Random(580231)
bits = "000000000001111111111111101111000001111111111111111111000100010111111111111111111100010000000101001111111111111111001111111111111111111000100000001000111111111111111111111111111111111100010000011001111111111111110101100111111111111111101100111111111111111000000000000111111110100110111111111111000000011111111111000000111111111110110011111111111010011011111111000000001111110000000011111011111111011001111110110000011101000011101000111010011001011001100000000000000"
assert len(bits) == comb(31,2)
seed = np.zeros((31,31), dtype=bool)
seed[np.triu_indices(31,1)] = np.frombuffer(bits.encode(),np.uint8) == 49
seed |= seed.T.copy()

def counts(A):
    r = np.triu(A,1).astype(np.int64)
    b = np.triu(~A,1).astype(np.int64)
    p = b
    for t in range(2,8):
        s = p.cumsum(0) if t%2 == 0 else p[:,::-1].cumsum(1)[:,::-1]
        p = b*(s-p)
    return int(((r@r@r@r)*r).sum()), int(p.sum())

def word(A):
    return ''.join('1' if x else '0' for x in A[np.triu_indices(len(A),1)])

def without(A,i):
    ix = [k for k in range(len(A)) if k!=i]
    return A[np.ix_(ix,ix)]

def put(A,g,x):
    n = len(A)
    keep = np.r_[0:g,g+1:n+1]
    T = np.zeros((n+1,n+1),dtype=bool)
    T[np.ix_(keep,keep)] = A
    T[g,keep] = T[keep,g] = x
    return T

# Each full copy using the inserted vertex yields a unit or binary clause
# on its incident colours. Generate ALL such clauses, grouping copies
# with the same incident edges. The old board must itself be an avoider.
def insertion_cnf(A,g):
    n = len(A)
    keep = np.r_[0:g,g+1:n+1]
    ids = np.insert(np.arange(1,n+1),g,0)
    cyc = np.r_[g:n,0:g]
    r = np.triu(A[np.ix_(cyc,cyc)],1)
    u,v = np.nonzero(r@r@r)
    neg = np.column_stack((-cyc[u]-1,-cyc[v]-1)).tolist()
    b = np.triu(np.ones((n+1,n+1),dtype=bool),1)
    b[np.ix_(keep,keep)] = np.triu(~A,1)
    F,Q = [None,b],[None,b]
    for t in range(2,8):
        f,q = F[-1],Q[-1]
        h,k = np.zeros_like(b),np.zeros_like(b)
        if t%2 == 0:
            h[1:,:] = np.logical_or.accumulate(f[:-1,:],axis=0)
            k[:,1:] = np.logical_or.accumulate(q[:,:-1],axis=1)
        else:
            h[:,:-1] = np.logical_or.accumulate(f[:,:0:-1],axis=1)[:,::-1]
            k[:-1,:] = np.logical_or.accumulate(q[:0:-1,:],axis=0)[::-1,:]
        F.append(b & h)
        Q.append(b & k)
    # First or last traversal vertex: exactly one incident blue edge.
    units = np.flatnonzero(Q[7][g,:] | F[7][:,g])
    pos = [[int(ids[j])] for j in units]
    # Internal traversal vertex: glue a prefix and suffix strictly inward.
    # On opposite sides of the join their vertices are disjoint except g.
    pairs = np.zeros_like(b)
    for t in range(1,7):
        if t%2:
            pairs |= np.triu(F[t][:,g,None] & Q[7-t][None,:,g],1)
        else:
            pairs |= np.triu(Q[7-t][g,:,None] & F[t][g,None,:],1)
    u,v = np.nonzero(pairs)
    pos += np.column_stack((ids[u],ids[v])).tolist()
    return neg+pos

def ext(A,g,phase=None):
    clauses = insertion_cnf(A,g)
    with Minisat22(bootstrap_with=clauses) as s:
        if phase is None:
            phase = [rng.random()<0.65 for _ in A]
        s.set_phases([i+1 if val else -i-1 for i,val in enumerate(phase)])
        if not s.solve():
            return None
        m = set(s.get_model())
        x = [i+1 in m for i in range(len(A))]
    T = put(A,g,x)
    assert counts(T)==(0,0)
    return T

def verify(A):
    n = len(A)
    r = A.tolist()
    nr = sum(r[a][b] and r[b][c] and r[c][d] and r[d][e] and r[e][a]
             for a,b,c,d,e in combinations(range(n),5))
    nb = sum(not(r[a][h] or r[h][b] or r[b][g] or r[g][c] or
                 r[c][f] or r[f][d] or r[d][e])
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    print("31-vertex lexicographic bits (1=red)",word(A),flush=True)
    print("direct counts red",nr,"of",comb(n,5),"blue",nb,"of",comb(n,8),flush=True)
    assert nr==nb==0
    paths = [{},{}]
    for a,b,c,d,e,f,g in combinations(range(n),7):
        for i,(w,key) in enumerate((((a,g,b,f,c,e,d),(d,e)),
                                    ((g,a,f,b,e,c,d),(a,g)))):
            if key not in paths[i] and all(not r[x][y] for x,y in zip(w,w[1:])):
                assert (all(r[d][j] for j in range(d+1,e)) if i==0 else
                        all(r[j][g] for j in range(a)))
                paths[i][key] = w
    for i,ws in enumerate(paths):
        G = nx.Graph()
        G.add_edges_from(ws)
        M = nx.max_weight_matching(G,maxcardinality=True)
        assert len(M)>=5
        print(("forward","reverse")[i],"matching number",len(M),"five witnesses",
              [tuple(v+1 for v in ws[tuple(sorted(e))]) for e in sorted(M)[:5]],flush=True)

# Check the clause generator against direct pattern counts on every
# possible neighbourhood for some small, asymmetric base boards.
for it in range(4):
    while True:
        t = np.triu(np.array([[rng.random()<.54 for _ in range(8)] for _ in range(8)]),1)
        A = t|t.T
        if counts(A)==(0,0):
            break
    for g in range(9):
        C = insertion_cnf(A,g)
        for mask in range(256):
            x = [(mask>>j)&1 for j in range(8)]
            good = all(any(bool(x[abs(z)-1])==(z>0) for z in c) for c in C)
            assert good==(counts(put(A,g,x))==(0,0))
print("insertion CNF validated; seed counts",counts(seed),flush=True)
assert counts(seed)==(0,1)

# First exhaust all single-vertex deletions, all cyclic cuts in both
# directions, all insertion gaps, and all colours at the inserted vertex.
seen, boards = set(), []
def register(A):
    key = np.packbits(A[np.triu_indices(len(A),1)]).tobytes()
    if key in seen:
        return False
    seen.add(key)
    boards.append(A)
    return True

for i in range(31):
    A = without(seed,i)
    for rev in (False,True):
        T = A[::-1,::-1] if rev else A
        for g in range(30):
            ix = np.r_[g:30,0:g]
            S = T[np.ix_(ix,ix)]
            if counts(S)==(0,0):
                register(S)
initial = len(boards)
print("distinct viable 30-vertex cut/deletion bases",initial,flush=True)
stats = Counter()

def probe(A):
    for g in range(31):
        T = ext(A,g)
        stats["31-gap probes"] += 1
        if T is not None:
            verify(T)
            return True
    stats["fully excluded 30-bases"] += 1
    return False

def run():
    for A in boards[:initial]:
        if probe(A):
            return
    print("exact one-vertex edit + recut neighbourhood exhausted",dict(stats),flush=True)
    # Explore additional 30-vertex bases by recolouring and relocating
    # one old vertex. No assumption on either matching is used to
    # reject an extension; an accepted 31-board must exhibit both.
    while monotonic()-start < 278:
        A = rng.choice(boards if rng.random()<.35 else boards[-min(60,len(boards)):])
        i = rng.randrange(30)
        U = without(A,i)
        gaps = [i]+rng.sample([g for g in range(30) if g!=i],8)
        rng.shuffle(gaps)
        for g in gaps:
            stats["30-gap probes"] += 1
            T = ext(U,g)
            if T is not None and register(T):
                if probe(T):
                    return
                break
        if len(boards)%500==0 and stats["30-gap probes"]%41==0:
            print("progress",len(boards),dict(stats),flush=True)
    print("time limit; no 31-vertex avoider in tested extensions",flush=True)

run()
print("distinct bases",len(boards),"initial",initial,"counts",dict(stats),flush=True)
```

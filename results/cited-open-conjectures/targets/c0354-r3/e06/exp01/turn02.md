```python
from itertools import product, combinations
from math import comb, prod
from time import monotonic
import numpy as np

P = 4305482709
cap = (4, 2, 2, 2, 2, 24)
swaps = list(combinations(range(1, 5), 2))
V, weights, base = [], [], []
for x in product(range(5), *([range(3)] * 4), range(12)):
    left = [x[0] + x[i] + x[j] for i, j in swaps]
    need = max(5, sum(x) - 11)
    if max(left) >= need:
        V.append(x)
        weights.append(prod(comb(c, k) for c, k in zip(cap, x)))
        base.append(left[0] >= need)
X = np.array(V, dtype=np.int8)
w = np.array(weights, dtype=np.int64)
A = np.array(base)
assert int(w[A].sum()) == P
idx = {x:i for i,x in enumerate(V)}
steps = [[] for _ in V]
for k,x in enumerate(V):
    for i,j in swaps:
        if x[i] < x[j]:
            y = list(x)
            y[i],y[j] = y[j],y[i]
            steps[k].append(idx[tuple(y)])
order = sorted(range(len(V)), key=lambda k:sum(i*V[k][i] for i in range(1,5)))

def close(D):
    for k in order:
        for j in steps[k]:
            D[k] |= D[j]

# Separate the two failure modes before taking the polarization closure.
# A feasible selection lies in one independent support of EACH graph.
G = np.empty((len(X),len(X)), dtype=bool)
H = np.empty_like(G)
for i,x in enumerate(X):
    d = X + x - np.array(cap, dtype=np.int8)
    G[i] = d.clip(0).sum(axis=1) < 2
    H[i] = (-d).clip(0).sum(axis=1) < 6
for D in (G,H):
    close(D)
    close(D.T)
    assert np.array_equal(D,D.T)
keep = ~(G.diagonal() | H.diagonal())
X,w,A = X[keep],w[keep],A[keep]
G,H = G[keep][:,keep],H[keep][:,keep]
assert len(X) == 2457 and int((G|H).sum()) == 2*216724

def quotient(D):
    _,rep,inv = np.unique(np.packbits(D,axis=1),axis=0,
                          return_index=True,return_inverse=True)
    inv = inv.ravel()
    Q = D[rep][:,rep]
    adj = [int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
           for row in Q]
    return adj,inv

g,gi = quotient(G)
h,hi = quotient(H)
M = np.zeros((len(g),len(h)),dtype=np.int64)
np.add.at(M,(gi,hi),w)
print("intersection / union quotient vertices, edges:",
      [(len(a),sum(x.bit_count() for x in a)//2) for a in (g,h)],flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

class Limit(Exception):
    pass

# Pivoted Bron-Kerbosch on the compatibility graph. The selected mask S
# plus all of R is an integer weight upper bound, even before branching.
def enumerate_heavy(adj, W, visit, deadline, stats, limit=None):
    W = list(map(int,W))
    full = sum(1<<i for i,v in enumerate(W) if v)
    comp = [full & ~(v | (1<<i)) for i,v in enumerate(adj)]
    def rec(S,R,B,ws,wr):
        stats[0] += 1
        if stats[0] % 256 == 0 and monotonic() >= deadline:
            raise Limit
        if ws+wr <= P:
            return
        if not R:
            if not B:
                stats[1] += 1
                visit(S,ws)
                if limit is not None and stats[1] >= limit:
                    raise Limit
            return
        u = min(bits(R|B),key=lambda j:(R & ~comp[j]).bit_count())
        todo = R & ~comp[u]
        for j in bits(todo):
            v = 1<<j
            new = R & comp[j]
            removed = R ^ new
            if removed.bit_count() < new.bit_count():
                wn = wr-sum(W[k] for k in bits(removed))
            else:
                wn = sum(W[k] for k in bits(new))
            rec(S|v,new,B & comp[j],ws+W[j],wn)
            R ^= v
            B |= v
            wr -= W[j]
            if ws+wr <= P:
                break
    rec(0,full,0,0,sum(W))

start = monotonic()
supports = []
st = [0,0]
try:
    enumerate_heavy(g,M.sum(axis=1),lambda s,v:supports.append((s,v)),
                    start+50,st,100000)
    first_complete = True
except Limit:
    first_complete = False
print("intersection supports above benchmark: nodes, leaves, complete",
      st,first_complete,flush=True)
if supports:
    print("raw weight range", min(v for _,v in supports),
          max(v for _,v in supports),flush=True)

# For each intersection support, reweight union classes by their surviving
# orbits only. Identical union neighborhoods can then be saturated together.
class Found(Exception):
    pass

second = [0,0]
finished = 0
try:
    for s,_ in sorted(supports,key=lambda t:-t[1]):
        if monotonic() >= start+236:
            raise Limit
        ws = M[list(bits(s))].sum(axis=0)
        def witness(t,size):
            I = np.array([bool(s>>int(i)&1) and bool(t>>int(j)&1)
                          for i,j in zip(gi,hi)])
            assert not (G|H)[I][:,I].any() and int(w[I].sum()) == size > P
            T = X[I & ~A]
            Y = X[A]
            bad = np.zeros(len(Y),dtype=bool)
            for x in T:
                d = Y+x-np.array(cap,dtype=np.int8)
                bad |= (d.clip(0).sum(1)<2) | ((-d).clip(0).sum(1)<6)
            added,removed = int(w[I & ~A].sum()),int(w[A][bad].sum())
            assert added > removed
            print("WITNESS: added, removed, net",added,removed,added-removed)
            print("T =",T.tolist(),flush=True)
            raise Found
        enumerate_heavy(h,ws,witness,start+236,second)
        finished += 1
except Limit:
    print("second-stage time limit",flush=True)
except Found:
    pass
print("intersection supports fully checked, second-stage nodes/leaves:",
      finished,second)
print("exhaustive exclusion:",first_complete and finished == len(supports))
```

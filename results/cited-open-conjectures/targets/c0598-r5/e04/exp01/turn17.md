```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Test the simultaneous version of the same obstruction: one hard-looking
# component for EVERY first guard, with a residual hole for EVERY second
# guard. Find the minimum number of false twins that make this happen in
# the 16-vertex Clebsch template, without assuming it implies evasion.
steps = (1, 2, 4, 8, 15)
A = [sum(1 << (i ^ s) for s in steps) for i in range(16)]
F = (1 << 16) - 1

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def grow(A, v, left, k):
    if k == 1:
        yield (v,)
        return
    for z in bits(A[v] & left):
        for p in grow(A, z, left & ~A[v], k-1):
            yield (v,)+p

def paths(A, R, k):
    for v in bits(R):
        for p in grow(A, v, R ^ (1 << v), k):
            if p[0] < p[-1]:
                yield p

def hole(A, R):
    for k in (4,5,6):
        for v in bits(R):
            # Delete the first vertex, find the remaining induced path,
            # then require the two endpoints and only those to see v.
            for p in paths(A, R & ~((1 << (v+1))-1), k-1):
                if A[v] >> p[0] & A[v] >> p[-1] & 1 and not any(A[v] >> x & 1 for x in p[1:-1]):
                    return (v,)+p
    return ()

constraints = []
for v,w in combinations(range(16),2):
    if not (A[v] >> w & 1):
        continue
    T = F & ~(A[v] | A[w] | (1 << v) | (1 << w))
    assert T.bit_count() == 6 and all((A[x] & T).bit_count() == 1 for x in bits(T))
    edges = tuple((1 << i) | (1 << j) for i,j in combinations(bits(T),2) if A[i] >> j & 1)
    constraints.append(edges)
assert len(constraints) == 40

# Each of the three missed edges blows up to a complete bipartite
# component. It contains a hole iff BOTH of its endpoints were doubled.
success = Counter()
best = []
for m in range(1 << 16):
    if all(any(m & e == e for e in choices) for choices in constraints):
        k = m.bit_count()
        success[k] += 1
        if not best or k < best[0].bit_count():
            best = [m]
        elif k == best[0].bit_count():
            best.append(m)
print("all successful doubled-block subsets by size:", sorted(success.items()))
m = min(best)
print("minimum size, number of minimizers, first minimizer:",m.bit_count(),len(best),list(bits(m)))

proj = list(range(16)) + list(bits(m))
n = len(proj)
G = [sum(1 << j for j,y in enumerate(proj) if A[x] >> y & 1) for x in proj]
full = (1 << n)-1
def mask(subset):
    return sum(1 << v for v in subset)
def core(v):
    x = proj[v]
    return mask(j for j,y in enumerate(proj) if y != x and not (A[x] >> y & 1))
def induced_sub(G, T):
    V = list(bits(T))
    return [mask(j for j,y in enumerate(V) if G[x] >> y & 1) for x in V]
def ball(G,v,T,d):
    M = 1 << v
    for _ in range(d):
        Z = M
        for i in bits(M):
            Z |= G[i] & T
        M = Z
    return M

def game(G,d,R):
    n = len(G)
    assert n <= 63
    N = np.array([a | (1 << j) for j,a in enumerate(G)],dtype=np.uint64)
    L = [list(bits(int(s))) for s in N]
    D = np.full((n,)*d,R,dtype=np.uint64)
    for axis in range(d):
        sh = [1]*d
        sh[axis] = n
        D &= ~N.reshape(sh)
    reps = tuple(np.array(t) for t in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        t = D[reps]
        history.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        E = np.zeros_like(D)
        for j in bits(R):
            E |= ((D >> j) & np.uint64(1))*N[j]
        for axis in range(d):
            slab = np.moveaxis(E,axis,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(slab[l],axis=0) for l in L]),0,axis)
        E &= D
        if np.array_equal(D,E):
            return history
        D = E

print("G order,edges,P5/P6:",
      n,sum(a.bit_count() for a in G)//2,[sum(1 for _ in paths(G,full,k)) for k in (5,6)])
res = Counter()
pair_holes = Counter()
for v in range(n):
    T = core(v)
    assert all(ball(G,x,T,4) == T for x in bits(T))
    assert not any(G[z] & T for z in bits(full & ~(T | G[v] | (1 << v))))
    H = induced_sub(G,T)
    h2 = game(H,2,(1 << len(H))-1)[-1]
    h3 = game(H,3,(1 << len(H))-1)[-1]
    ha = game(G,2,T)[-1]
    res[h2[1]==len(H)*(len(H)+1)//2, h3==(0,0), ha==(0,0)] += 1
    for w in range(n):
        C = hole(G,T & ~(G[w] | (1 << w)))
        assert C
        pair_holes[len(C)] += 1
print("first guards by (intrinsic two evade all openings, intrinsic three win,"
      " ambient two clear chosen K):",dict(res))
print("ordered guard pairs by shortest hole length in that same K:",dict(pair_holes))
print("unrestricted two, three:",game(G,2,full),game(G,3,full))
print("dominating subsets of sizes 3 and 4:",[
    sum(all(any(v==j or G[v] >> j & 1 for v in P) for j in range(n)) for P in combinations(range(n),k))
    for k in (3,4)])
# Exhibit the actual marked C6, P5, and two hole witnesses.
def first_marking():
    for C0 in combinations(range(16),6):
        T = mask(C0)
        if not all((G[v] & T).bit_count()==2 for v in C0):
            continue
        if ball(G,C0[0],T,5)!=T:
            continue
        c = [C0[0],min(bits(G[C0[0]] & T))]
        while len(c)<6:
            c.append(next(bits(G[c[-1]] & T & ~mask(c))))
        K = core(c[0])
        for p in paths(G,K,5):
            if len(set(p)&set(c))>=2 and p[2]!=c[3]:
                return c,p,hole(G,K & ~(G[c[3]] | (1<<c[3]))),hole(G,K & ~(G[p[2]] | (1<<p[2])))
print("marked C6, P5, antipode hole, midpoint hole:",first_marking())
```

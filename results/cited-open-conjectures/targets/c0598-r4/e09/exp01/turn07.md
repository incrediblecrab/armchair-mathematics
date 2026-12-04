```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def pathcounts(A,k):
    def dfs(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        return sum(dfs(j,r&~A[i],d-1) for j in bits(opts))
    return sum(dfs(i,((1<<len(A))-1)^(1<<i),k-1) for i in range(len(A)))//2

def graph(n,E):
    A = [0]*n
    for i,j in E:
        A[i] |= 1<<j
        A[j] |= 1<<i
    return A

# With one mobile at x, send the other x->v->y. If the robber's
# component D of H-M_x touches M_y, its component C of H-(M_x U M_y)
# at the resulting (x,y) row has a neighbor b in M_y-M_x.
# If C does not touch M_x-M_y, keep y and walk the other cop to b;
# C is then sealed by y and b is complete to C by the uniformity rule.
# For the remaining case take s in C and neighbors a in X, b in Y.
# This roots the game at an explicit 6-vertex pattern with one optional edge.
for chord in [False,True]:
    v,x,y,a,s,b = range(6)
    E = [(v,x),(x,a),(a,s),(s,b),(b,y),(y,v)] + ([(a,b)] if chord else [])
    A = graph(6,E)
    F = 63
    assert pathcounts(A,6)==0
    legal = [m for m in range(0,64,2) if not pathcounts(add(A,m),6)]
    # Types 0,1,2 are the actual vertices a,s,b. Subsequent types
    # are external H vertices with the indicated neighborhood in this core.
    types = [("core",i) for i in [a,s,b]]+[("mask",m) for m in legal]
    h = len(types)
    R = [1<<i for i in range(h)]
    cover = []
    for kind,m in types:
        cover.append((A[m]|(1<<m)) if kind=="core" else m)
    for i,j in combinations(range(h),2):
        ti,mi = types[i]
        tj,mj = types[j]
        if ti=="core":
            ok = bool((A[mj] if tj=="core" else mj)&(1<<mi))
        else:
            G = add(add(A,mi),mj|(1<<6))
            ok = not pathcounts(G,6)
        if ok:
            R[i] |= 1<<j
            R[j] |= 1<<i
    pos = list(combinations_with_replacement(range(6),2))
    moves = {C:set(tuple(sorted(D)) for D in product(
        *(list(bits(A[i]|1<<i)) for i in C))) for C in pos}
    W = {C:sum(1<<r for r,U in enumerate(cover)
               if not U&((1<<C[0])|(1<<C[1]))) for C in pos}
    initial = W.copy()
    hist = []
    while True:
        hist.append((sum(row.bit_count() for row in W.values()),
                     W[x,y].bit_count(), bool(W[x,y]&2)))
        T = {D:sum(1<<r for r in range(h) if R[r]&row) for D,row in W.items()}
        V = W.copy()
        for C in pos:
            for D in moves[C]:
                V[C] &= T[D]
        if V==W:
            break
        W = V
    print("optional_ab",chord,"P6_free_masks",legal,
          "fixed_point_(states,xy_row_count,s_in_xy)",hist,flush=True)
    if W[x,y]&2:
        print("from_s_at_xy: cop move => surviving neighbor types",
              {D:[types[r] for r in bits(R[1]&W[D])] for D in sorted(moves[x,y])},
              flush=True)
    # Check the EXACT incidence-uniformity condition at a single step.
    # Any actual C-neighbor of s in X or Y is complete to C. In
    # particular that vertex cannot be adjacent to exactly one of two
    # adjacent neutral vertices, even when neither is an original anchor.
    print("neutral masks at xy fixed point",
          [types[r] for r in bits(W[x,y])],
          "safe moves x,y on the bare core",
          [D for D in sorted(moves[x,y])
           if not any((R[1] & initial[D]) & (1<<j) for j in range(3))],
          flush=True)
```

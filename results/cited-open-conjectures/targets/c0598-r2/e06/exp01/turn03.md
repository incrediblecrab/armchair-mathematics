```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import comb
from shutil import which
import networkx as nx

print("Local enumeration tools:", {s: bool(which(s)) for s in ("geng", "nauty-geng", "g++")}, flush=True)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, mask):
    b = 1 << len(A)
    return tuple(a | (b if mask >> i & 1 else 0) for i,a in enumerate(A)) + (mask,)

def components(A):
    left = (1 << len(A)) - 1
    while left:
        C = front = left & -left
        while front:
            u = 0
            for i in bits(front):
                u |= A[i]
            front = u & ~C
            C |= front
        yield C
        left &= ~C

def p6(A):
    def dfs(v, allowed, n):
        choices = A[v] & allowed
        if n == 5:
            return bool(choices)
        rest = allowed & ~A[v]
        return any(dfs(w, rest, n+1) for w in bits(choices))
    return any(dfs(i, ((1 << len(A))-1) ^ (1 << i), 1) for i in range(len(A)))

def guarded_win(A, C):
    # One mobile cop; stationary cops confine the robber to component C.
    N = [v | 1<<i for i,v in enumerate(A)]
    moves = [list(bits(z)) for z in N]
    R = [(1<<r, N[r] & C) for r in bits(C)]
    W = [v & C for v in N]
    while C not in W:
        after = [sum(b for b,nb in R if not (nb & ~w)) for w in W]
        U = W[:]
        for i,js in enumerate(moves):
            for j in js:
                U[i] |= after[j]
        if U == W:
            return False
        W = U
    return True

# Independently regenerate the size-eight branch, the entrance size newly
# possible at Delta=9.  Its entrance x sees eight vertices Y of R and misses
# five vertices D. Guard g and x; only a non-cop-win component B of D matters.
# Board labels: 0..4 = D, 5 = g, 6 = x, 7 onward = vertices of Y.
for G in nx.graph_atlas_g():
    if len(G) != 5:
        continue
    D = tuple(sum(1<<j for j in G[i]) for i in range(5))
    CC = list(components(D))
    hard = [C for C in CC if not guarded_win(D,C)]
    if not hard:
        continue
    assert len(hard) == 1
    B = hard[0]
    base = add(add(D,0), 1<<5)
    T = []
    for m in range(32):
        A = add(base, m | 1<<6)
        if not p6(A) and not guarded_win(A,B):
            T.append(m)
    P = {}
    for a,b in combinations_with_replacement(T,2):
        opts = 0
        for e in (0,1):
            A = add(add(base, a | 1<<6), b | 1<<6 | e<<7)
            if not p6(A) and not guarded_win(A,B):
                opts |= 1<<e
        P[a,b] = opts

    autos = [p for p in permutations(range(5)) if all(
        ((D[i]>>j) ^ (D[p[i]]>>p[j])) & 1 == 0
        for i,j in combinations(range(5),2))]
    actions = [tuple(sum(1<<p[i] for i in bits(m)) for m in T) for p in autos]
    actions = [dict(zip(T,a)) for a in set(actions)]
    cap = [8-z.bit_count() for z in D]
    count = Counter()
    reps = []
    def visit(M, start, used, forced, cover):
        if len(M) == 8:
            if not all(cover & C for C in CC):
                return
            count["pair_and_degree_feasible"] += 1
            if any(tuple(sorted(action[m] for m in M)) < M for action in actions):
                return
            count["orbits"] += 1
            # R is disconnected if even setting every permitted Y-Y edge
            # cannot connect it; x is NOT in R.
            A = D
            for i,m in enumerate(M):
                a = m
                for j in range(i):
                    if P[M[j],m] & 2:
                        a |= 1<<(5+j)
                A = add(A,a)
            if len(list(components(A))) != 1:
                return
            count["possibly_connected_orbits"] += 1
            if len(reps) < 4:
                reps.append(M)
            return
        for k in range(start,len(T)):
            m = T[k]
            if any(used[j] == cap[j] for j in bits(m)):
                continue
            opts = [P[a,m] for a in M]
            if 0 in opts:
                continue
            f = [z + (o==2) for z,o in zip(forced,opts)] + [opts.count(2)]
            if any(z + a.bit_count() > 8 for z,a in zip(f,M+(m,))):
                continue
            u = [z + ((m>>j)&1) for j,z in enumerate(used)]
            visit(M+(m,), k, u, f, cover|m)
    print("D",D,"B",B,"types",T,"raw multisets",comb(len(T)+7,8),
          "pair option histogram",dict(Counter(P.values())),flush=True)
    visit((),0,[0]*5,[],0)
    print("results",dict(count),"first representatives",reps,flush=True)
```

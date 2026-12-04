```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def path6(A):
    def dfs(i,r,k,used):
        if k==1:
            return used
        for j in bits(r&A[i]):
            z = dfs(j,r&~A[i],k-1,used|(1<<j))
            if z:
                return z
        return 0
    f = (1<<len(A))-1
    for i in range(len(A)):
        z = dfs(i,f^(1<<i),6,1<<i)
        if z:
            return z
    return 0

# Exactly two exclusives on one side, three on the other. The larger
# gateway is the three-exclusive side. At (x,y) take one representative
# of the robber's neutral component. Every exclusive is complete or
# anticomplete to this component. The component must touch both sides,
# and neither side's touching vertices may have a universal vertex:
# otherwise one cop stays at the opposite gateway while the other moves
# to that vertex, covering the whole component and all exits on its side.
perms = [p+q for p in permutations(range(2)) for q in permutations(range(2,5))]
def relabel(rows,mask,p):
    return (tuple(sum(((rows[p[i]]>>p[j])&1)<<j for j in range(5))
                  for i in range(5)),
            sum(((mask>>p[j])&1)<<j for j in range(5)))

def census(A,mask):
    # 0..4 = exclusives; 5,6 = gateways; 7 = guard; 8 = robber.
    B = add(add(add(add(A,3),28),96),mask)
    if path6(B):
        return None
    opts = [m for m in range(1,32) if m!=mask and not path6(add(B,m))]
    F = (1<<len(opts))-1
    G = B[:]
    for m in opts:
        G = add(G,m)
    C = [s|(1<<i) for i,s in enumerate(G)]
    P = [p for p in combinations_with_replacement(range(8),2) if 5 in p or 6 in p]
    pos = P.index((5,6))
    moves = [[j for j,(a,b) in enumerate(P)
              if ((C[u]>>a&1) and (C[v]>>b&1)) or
                 ((C[u]>>b&1) and (C[v]>>a&1))] for u,v in P]
    safe = [~(C[a]|C[b]) for a,b in P]
    neigh = [0]*32
    for m in range(1,32):
        i = (m&-m).bit_length()-1
        neigh[m] = neigh[m&(m-1)]|C[i]
    # One representative per neutral incidence type is exact for these
    # restricted cops: passing realizes within-component robber moves.
    @lru_cache(None)
    def survives(f):
        H = 31|256|(f<<9)
        W = [s&H for s in safe]
        while W[pos]&256:
            T = [r|neigh[r&31] for r in W]
            # Each retained neutral type also reaches its exclusives.
            for j,r in enumerate(W):
                for i in bits(r>>8):
                    T[j] |= G[8+i]&31
            V = W[:]
            for j,L in enumerate(moves):
                for q in L:
                    V[j] &= T[q]
            if V==W:
                return True
            W = V
        return False

    minimal = []
    calls = bad = 0
    if survives(F):
        # Enumerate inclusion-minimal, jointly realizable profiles.
        # A failed profile rules out all its subsets. A witnessed P6
        # rules out every profile containing its optional vertices.
        with Solver(name='g3') as sol:
            for j in range(len(opts)):
                sol.add_clause([j+1,-j-1])
            sol.set_phases(list(range(1,len(opts)+1)))
            while sol.solve():
                calls += 1
                f = sum(1<<(j-1) for j in sol.get_model() if j>0)
                if not survives(f):
                    sol.add_clause([j+1 for j in bits(F^f)])
                    continue
                for j in list(bits(f)):
                    if survives(f^(1<<j)):
                        f ^= 1<<j
                ids = list(bits(f))
                K = B[:]
                for j in ids:
                    K = add(K,opts[j])
                witness = path6(K)
                if witness:
                    bad += 1
                    sol.add_clause([-(ids[j]+1) for j in bits(witness>>9)])
                else:
                    minimal.append(tuple(opts[j] for j in ids))
                    sol.add_clause([-(j+1) for j in ids])
    return len(opts),minimal,calls,bad

seen = set()
counts = Counter()
sizes = Counter()
profile_examples = []
for cross in range(64):
    for inner in range(8):
        A = [0]*5
        for k,(i,j) in enumerate([(i,j) for i in range(2) for j in range(2,5)]
                                  +list(combinations(range(2,5),2))):
            if (cross|(inner<<6))>>k&1:
                A[i] |= 1<<j
                A[j] |= 1<<i
        for t in (15,23,27,31):
            Y = t&28
            if any(not (Y&~(A[j]|(1<<j))) for j in bits(Y)):
                continue
            key = min(relabel(A,t,p) for p in perms)
            if key in seen:
                continue
            seen.add(key)
            ans = census(A,t)
            if ans is None:
                continue
            no,mini,queries,illegal = ans
            counts["legal_base_orbits"] += 1
            counts["profile_oracle_queries"] += queries
            counts["illegal_minima_blocked"] += illegal
            if not mini:
                counts["no_root_survival"] += 1
                continue
            counts["root_survival_with_gateway_occupied"] += 1
            counts["joint_minimal_profiles"] += len(mini)
            sizes.update(map(len,mini))
            profile_examples.append((cross,inner,t,no,len(mini),mini[:3]))
print("base_orbits_after_immediate_moves",len(seen),"counts",dict(counts))
print("sizes_of_minimal_extra_neutral_families",dict(sizes))
print("surviving_cross_inner_touch_options_count_examples",profile_examples)
```

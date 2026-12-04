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

def pathcount(A,k,first=False):
    def dfs(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        t = 0
        for j in bits(opts):
            t += dfs(j,r&~A[i],d-1)
            if first and t:
                break
        return t
    t = 0
    for i in range(len(A)):
        t += dfs(i,((1<<len(A))-1)^(1<<i),k-1)
        if first and t:
            return 1
    assert t%2==0
    return t//2

def arena(A,positions,robber):
    pos = set(positions)
    C = [s|(1<<i) for i,s in enumerate(A)]
    moves = {p:{tuple(sorted(q)) for q in product(*(bits(C[i]) for i in p))}&pos
             for p in pos}
    W = {p:robber for p in pos}
    for p in pos:
        for i in p:
            W[p] &= ~C[i]
    cache = {0:0}
    def dil(s):
        if s not in cache:
            b = s & -s
            cache[s] = dil(s^b) | (C[b.bit_length()-1]&robber)
        return cache[s]
    hist = []
    while True:
        hist.append((sum(s.bit_count() for s in W.values()),sum(bool(s) for s in W.values())))
        T = {p:dil(s) for p,s in W.items()}
        V = W.copy()
        for p in pos:
            for q in moves[p]:
                V[p] &= T[q]
                if not V[p]:
                    break
        if V==W:
            return W,hist
        W = V

# Test the whole |X|=|Y|=2 subcase, with X=M_x-M_y and Y=M_y-M_x.
# At (x,y) a neutral component touching only one side is sealed by
# keeping that gateway and walking the other cop to a neighbor of C.
# If Y has a vertex b touching C that dominates all Y-neighbors of C,
# the move (x,b) wins immediately; symmetrically for X. Thus the
# only remaining C touches all four exclusives, with no within-side edge.
#
# Keep at least one of x,y occupied, and never enter a neutral component.
# Shared-mask vertices are then unavailable to the robber. By uniformity,
# every neutral component is exactly one robber type, determined by its
# four incidence bits. Distinct components have no edges to each other.
# Each type has an actual representative, so their induced quotient must
# be P6-free. Multiplicity and internal edges cannot help against these
# restricted cops. Type zero is unreachable from the starting component.
def build(cross,types):
    # 0,1 = X; 2,3 = Y; 4,5,6 = x,y,v; 7 = initial neutral s.
    A = [0]*4
    for i,j in product(range(2),repeat=2):
        if cross>>(2*i+j)&1:
            A[i] |= 1<<(j+2)
            A[j+2] |= 1<<i
    A = add(add(add(A,3),12),48)
    for m in types:
        A = add(A,m)
    return A

stats = Counter()
rounds = Counter()
examples = {}
for cross in range(16):
    base = build(cross,[15])
    if pathcount(base,6,True):
        stats["cross_patterns_already_illegal"] += 1
        continue
    opts = [m for m in range(1,15) if not pathcount(add(base,m),6,True)]
    # An induced P6 has independence number 3, so at most three optional
    # neutral representatives participate in any forbidden path.
    forbidden = []
    for k in (2,3):
        for I in combinations(range(len(opts)),k):
            ss = sum(1<<j for j in I)
            if any(ss&f==f for f in forbidden):
                continue
            if pathcount(build(cross,[15]+[opts[j] for j in I]),6,True):
                forbidden.append(ss)
    N = 1<<len(opts)
    legal = [all(s&f!=f for f in forbidden) for s in range(N)]
    maximal = [s for s in range(N) if legal[s] and
               all(not legal[s|(1<<j)] for j in bits((N-1)^s))]
    stats["legal_type_families"] += sum(legal)
    stats["maximal_type_families"] += len(maximal)
    for s in maximal:
        types = [15]+[opts[j] for j in bits(s)]
        A = build(cross,types)
        assert not pathcount(A,6,True)
        P = [p for p in combinations_with_replacement(range(7),2)
             if 4 in p or 5 in p]
        H = ((1<<len(A))-1)^112
        W,hist = arena(A,P,H)
        survives = bool(W[4,5] & (1<<7))
        stats["restricted_root_survivors"] += survives
        if not survives:
            # First horizon at which the particular starting state is lost.
            # Obtain it independently by recording the row every iteration.
            rounds[len(hist)-1] += 1
        else:
            # Real order >=12, even for the smallest quotient. Use a clique
            # of eight true twins instead of s. Recheck all induced paths and
            # solve with the mobile cops no longer position-restricted.
            E = A[:]
            for _ in range(7):
                E = add(E,E[7]|(1<<7))
            n = len(E)
            HE = ((1<<n)-1)^112
            assert not pathcount(E,6,True)
            Q,hh = arena(E,combinations_with_replacement(range(n),2),HE)
            hits = bool(Q[4,5] & (1<<7))
            stats["expanded_exact_guarded_xy_survivors"] += hits
            if hits or "restricted_only" not in examples:
                key = "guarded" if hits else "restricted_only"
                if key not in examples:
                    V,h3 = arena(E,combinations_with_replacement(range(n),3),(1<<n)-1)
                    examples[key]=(cross,types,n,pathcount(E,6),hist,hh,h3,
                                   Q[4,4],Q[4,5],all(V.values()))
                    print("representative",key,examples[key],flush=True)
    print("cross",cross,"eligible_extra_types",len(opts),
          "legal",sum(legal),"maximal",len(maximal),flush=True)
print("totals",dict(stats),"restricted_stabilization_rounds_on_cleared_roots",dict(rounds))
```

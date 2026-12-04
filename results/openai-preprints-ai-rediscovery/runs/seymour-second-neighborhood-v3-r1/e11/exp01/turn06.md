```python
from itertools import combinations
from collections import Counter
import networkx as nx
import sympy as sp

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def geometry(F, w):
    n = len(w)
    cover, mass = [0] * (1 << n), [0] * (1 << n)
    for S in range(1, 1 << n):
        bit = S & -S
        i = bit.bit_length() - 1
        cover[S] = cover[S ^ bit] | bit | F[i]
        mass[S] = mass[S ^ bit] + w[i]
    R = [cover[S] for S in F]
    b = [2 * mass[S] - mass[T] for S, T in zip(F, R)]
    return R, b, cover, mass

def forced(F, b, lo):
    I = sum(1 << i for i, x in enumerate(b) if x <= 0)
    while True:
        J = I | sum(1 << i for i, x in enumerate(b) if x <= lo and F[i] & I)
        if I == J:
            return I
        I = J

def safe_cut(F, w, allowed):
    # Source-side left vertices are O; their forced right vertices are cover(O).
    n = len(w)
    source, sink = 2*n, 2*n+1
    N = nx.DiGraph()
    N.add_nodes_from((source, sink))
    total = 2 * sum(w[i] for i in bits(allowed))
    for j in range(n):
        N.add_edge(n+j, sink, capacity=w[j])
    for i in bits(allowed):
        N.add_edge(source, i, capacity=2*w[i])
        for j in bits(F[i] | (1 << i)):
            N.add_edge(i, n+j, capacity=total+1)
    cap, (S, _) = nx.minimum_cut(N, source, sink)
    O = sum(1 << i for i in bits(allowed) if i in S)
    return total-cap, O

def closure_trace(F, R, b, mass, O):
    I = sum(1 << i for i, x in enumerate(b) if x <= 0)
    trace = [I]
    while not O & I:
        lower = max([0] + [mass[O & ~R[k]] - b[k] for k in bits(I)])
        J = I | sum(1 << i for i, x in enumerate(b) if x <= lower and F[i] & I)
        if J == I:
            return True, trace
        I = J
        trace.append(I)
    return False, trace

def solve_pair(F, w, designated):
    R, b, C, W = geometry(F, w)
    allv = (1 << len(w))-1
    profit = [2*W[O] - W[C[O]] for O in range(allv+1)]
    knots = sorted({0} | {x for x in b if x > 0})
    accepted = set()
    cutmax = exactmax = 0
    positive_without_budgets = set()
    for lo, hi in zip(knots, knots[1:] + [None]):
        # A feasible solution at a knot persists just to its right.
        I = forced(F, b, lo)
        if hi is not None and any(-b[i] >= hi for i in bits(I)):
            continue
        outside = allv ^ I
        safe = outside
        for i in bits(I):
            safe &= R[i]
        gain, witness = safe_cut(F, w, safe)
        assert not witness & ~safe and gain == profit[witness]
        cutmax = max(cutmax, gain)
        O = outside
        while True:
            if profit[O] > 0:
                positive_without_budgets.add(O)
            if hi is None or all(W[O & ~R[i]] < b[i]+hi for i in bits(I)):
                accepted.add(O)
                exactmax = max(exactmax, profit[O])
            if not O:
                break
            O = (O-1) & outside
    assert cutmax <= exactmax
    for O in range(allv+1):
        yes, _ = closure_trace(F, R, b, W, O)
        assert yes == (O in accepted)
    yes, trace = closure_trace(F, R, b, W, designated)
    return b, profit[designated], trace, cutmax, exactmax, len(positive_without_budgets)

# Exact near-counterexamples: fix every row except vertex 0 to gap 1.
# Deleting {0,s} leaves no exceptional exterior equation. This separates use
# of the deleted vertex's own strictness from all surviving unit-gap equations.
for n in (5, 7, 9, 11, 13):
    m = n//2
    G = [sum(1 << ((i+k) % n) for k in range(1, m+1)) for i in range(n)]
    M = sp.Matrix(n, n, lambda i,j: 0 if i == j else
                  (1 if G[i] & (1 << j) else -1))
    A = M.copy()
    A[0,:] = sp.eye(n)[0,:]
    x = A.inv() * sp.Matrix([0] + [1]*(n-1))
    x = [v-min(x)+2 for v in x]
    den = int(sp.ilcm(*(v.q for v in x)))
    w0 = [int(den*v) for v in x]
    assert list(M*sp.Matrix(w0)) == [-(n-1)*den] + [den]*(n-1)
    counts, examples = Counter(), []
    for s in range(1,n):
        live = [i for i in range(n) if i not in (0,s)]
        pack = lambda S: sum(1 << j for j,v in enumerate(live) if S & (1 << v))
        F = [pack(G[i]) for i in live]
        w = [w0[i] for i in live]
        O = pack(G[s])
        b, gain, trace, safe, exact, loose = solve_pair(F, w, O)
        counts['pairs'] += 1
        counts['positive_designated'] += gain > 0
        counts['positive_designated_no_seed_collision'] += gain > 0 and not (trace[0] & O)
        counts['positive_designated_needs_two_rounds'] += gain > 0 and len(trace) >= 3
        counts['loose_positive_pair'] += loose > 0
        counts['safe_positive_pair'] += safe > 0
        counts['exact_positive_pair'] += exact > 0
        if gain > 0 and trace[-1] & O:
            examples.append((len(trace), s, [live[i] for i in bits(O)], b, gain,
                             [[live[i] for i in bits(I)] for I in trace]))
    print("n", n, "weight denominator", den, "weight numerators", w0)
    print(dict(counts))
    if examples:
        print("longest designated obstruction (rounds+1,s,O,b,gain,incoming iterates):",
              max(examples))
```

```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(vertices):
    return sum(1 << x for x in vertices)

def join_witness(A):
    def extend(x, unused, remaining):
        if not remaining:
            return (x,)
        for y in bits(A[x] & unused):
            tail = extend(y, unused ^ (1 << y), remaining - 1)
            if tail is not None:
                return (x,) + tail
        return None

    for a,b,c,d in combinations((i for i in range(14) if A[i].bit_count() >= 9), 4):
        ab = A[a] & A[b]
        if not (A[a] >> b & 1 and ab >> c & 1):
            continue
        abc = ab & A[c]
        if not (abc >> d & 1):
            continue
        P = abc & A[d]
        if P.bit_count() >= 6:
            for x in bits(P):
                p = extend(x, P ^ (1 << x), 5)
                if p is not None:
                    return (a,b,c,d), p
    return None

def additions(A):
    for x,y in combinations(range(14), 2):
        if not (A[x] >> y & 1):
            A[x] ^= 1 << y
            A[y] ^= 1 << x
            w = join_witness(A)
            A[x] ^= 1 << y
            A[y] ^= 1 << x
            yield (x,y), w

# Positive control for the same target: K4 joined to the 10-vertex tree.
T = [0]*14
for x,y in combinations(range(14), 2):
    if x < 4 or (x == 4 and 5 <= y <= 7) or (y >= 8 and x == 5+(y-8)//2):
        T[x] |= 1 << y
        T[y] |= 1 << x
assert sum(t.bit_count() for t in T) == 110 and join_witness(T) is None
control = list(additions(T))
assert len(control) == 36 and all(w is not None for _,w in control)
print("55-edge control: free, all 36 nonedges witnessed", flush=True)

def completions(lower, cap):
    # Choose the higher-labeled neighbors of i once; enumerate every feasible G[U].
    B = [0]*7
    def step(i, budget):
        if i == 7:
            yield tuple(B)
            return
        deficits = [max(0, lower[j]-B[j].bit_count()) for j in range(i,7)]
        if max(deficits) > 6-i or sum(deficits) > 2*budget:
            return
        for k in range(deficits[0], min(budget,6-i)+1):
            for J in combinations(range(i+1,7), k):
                M = mask(J)
                B[i] ^= M
                for j in J:
                    B[j] ^= 1 << i
                yield from step(i+1, budget-k)
                for j in J:
                    B[j] ^= 1 << i
                B[i] ^= M
    yield from step(0, cap)

total = Counter()
best = 92
for idx,H in enumerate(nx.graph_atlas_g()):
    if len(H) != 6:
        continue
    total["D types"] += 1
    d = H.number_of_edges()
    D = [mask(H[i]) for i in range(6)]
    Q = [q for q in range(64) if q.bit_count() == 4 and
         all((D[i] | 1 << i) & q == q for i in bits(q))]
    if len(Q) < 2 or d > 13:
        continue
    total["eligible D types"] += 1
    M = [m for m in range(64) if any(m & q == q for q in Q)]
    aut = [{m:mask(p[i] for i in bits(m)) for m in M}
           for p in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    seen = set()
    ct = Counter()
    for a in combinations_with_replacement(M,7):
        z = sum(m.bit_count() for m in a)-28
        S = 26-2*d-z
        if S < 0 or any(all(m&q == q for m in a) for q in Q):
            continue
        A = [x | 64 for x in D] + [63] + list(a)
        for u,m in enumerate(a,7):
            for i in bits(m):
                A[i] |= 1 << u
        # Universal vertices cannot beat 55, by Prop. 2.4 and Thm. 1.2.
        if any(not 6 <= A[i].bit_count() <= 12 for i in range(6)):
            continue
        ct["profiles"] += 1
        if a in seen:
            continue
        seen.update(tuple(sorted(p[m] for m in a)) for p in aut)
        ct["orbits"] += 1
        good = []
        for q in Q:
            P = (1 << 14)-1
            for i in bits(q):
                P &= A[i]
            if P.bit_count() >= 6:
                good.append(q)
        # When vu cannot be a path edge, u must be a center (v cannot).
        # Thus d_G(u) >= 8; this uses only A[0:6], already completely fixed.
        excess = [0 if any(m&q == q for q in good) else 2 for m in a]
        if sum(excess) > S:
            continue
        ct["direct-search orbits"] += 1
        lower = [6+e-m.bit_count() for e,m in zip(excess,a)]
        for B in completions(lower, 20-d-z):
            ct["completions"] += 1
            G = A[:7] + [m | (b << 7) for m,b in zip(a,B)]
            if join_witness(G) is not None:
                ct["already contains target"] += 1
                continue
            ct["free"] += 1
            cert = list(additions(G))
            failed = sum(w is None for _,w in cert)
            best = min(best, failed)
            ct["nonedges tested"] += len(cert)
            ct["unsuccessful additions"] += failed
            if failed == 0:
                print("COUNTEREXAMPLE rows", G, "certificates", cert, flush=True)
                ct["saturated"] += 1
    total.update(ct)
    if ct:
        print("atlas", idx, dict(ct), flush=True)
print("TOTAL", dict(total), "saturated", total["saturated"],
      "minimum unsuccessful additions among free completions", best)
```

```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter

# Contract the initial interval X=L+{s1} to one least vertex z.
# Colour zj blue iff some x in X sees j in blue. A blue AP5 through z
# lifts: its least vertex needs only the edge to its greatest vertex.
# X has a red triangle (10-vertex obstruction), so a red K4 through z
# would lift to a red K6. It suffices to find two of s2,s3,s4 with a
# common private red edge: then those two + R cannot have a red K4
# either, leaving a K4/AP5-avoiding graph on 1+2+12=15 vertices.

def has_edge(A, U):
    while U:
        x = U & -U
        U ^= x
        if A[x.bit_length()-1] & U:
            return True
    return False

def ordered_graphs(A=(), started=0):
    # started contains b if earlier columns already gave b<c<d with
    # bd,cd blue. A new blue column B is legal iff no started member
    # of B has an earlier member of B. Its red complement must be
    # independent to preserve triangle-freeness.
    n = len(A)
    if n == 9:
        yield A, started
        return
    full = (1 << n)-1
    for B in range(1 << n):
        if started & B & ~(B & -B):
            continue
        U = full ^ B
        if has_edge(A,U):
            continue
        H = tuple(x | (((U >> i) & 1) << n) for i,x in enumerate(A)) + (U,)
        new_starts = B ^ (1 << (B.bit_length()-1)) if B else 0
        yield from ordered_graphs(H,started | new_starts)

blue9, triple_hist, badpair_graphs = Counter(), Counter(), Counter()
for A, started in ordered_graphs():
    blue9[36-sum(x.bit_count() for x in A)//2] += 1
    # Independently validate the generated graph and its start mask.
    def red(i,j):
        return (A[i] >> j) & 1
    assert not any(red(a,b) and red(a,c) and red(b,c) for a,b,c in C(range(9),3))
    assert all(red(a,e) or red(b,e) or red(b,d) or red(c,d)
               for a,b,c,d,e in C(range(9),5))
    assert started == sum(1 << b for b in {b for b,c,d in C(range(9),3)
                                           if not (red(b,d) or red(c,d))})

    # Each real separator column, restricted to L, is contained in one
    # maximal legal B. Enlarging B only destroys private red witnesses.
    legal = [B for B in range(512) if not (started & B & ~(B & -B))]
    maximal = [B for B in legal if all(B>>j&1 or (B | 1<<j) not in legal
                                        for j in range(9))]
    ext = {(B,D):has_edge(A,511 ^ (B | D)) for B in maximal for D in maximal}
    badpair_graphs[sum(not ext[B,D] for B,D in CR(maximal,2))] += 1
    for B,D,F in CR(maximal,3):
        triple_hist[ext[B,D] + ext[B,F] + ext[D,F]] += 1

print("all ordered triangle-free AP5-free private graphs, by blue edges:",dict(sorted(blue9.items())))
print("graphs by number of nonextendible maximal column pairs:",dict(sorted(badpair_graphs.items())))
print("triples of maximal columns by number of extendible pairs:",dict(sorted(triple_hist.items())))
assert sum(blue9.values()) == 1174 and triple_hist[0] == 0

# Independently recheck the 15-vertex obstruction without SAT or graph
# isomorphism. AP5 peeling gives <=39 blue edges. Every red degree is
# <=9: in a triangle-free AP5-free graph on 10 vertices, each red degree
# is <=4, forcing >=25 blue edges, whereas peeling allows only 24.
# Hence some pivot has blue degree 5. A=its 9 red neighbours; B=its
# 5 blue neighbours. x[j] counts the blue edges from j in B to A.
min_A = min(blue9)
budget15 = 39
def vectors(low,cap,prefix=()):
    if not low:
        yield prefix
        return
    for x in range(low[0], min(9,cap-sum(low[1:]))+1):
        yield from vectors(low[1:],cap-x,prefix+(x,))

E = list(C(range(5),2))
stats = Counter()
by_cb = Counter()
for mask in range(1<<10):
    reds = {p for t,p in enumerate(E) if mask>>t&1}
    if any(sum(p in reds for p in C(q,2)) in (0,6) for q in C(range(5),4)):
        continue  # red K4 forbidden; blue K4 extends by the pivot to K5
    stats["eligible labelled B masks"] += 1
    cb = 10-len(reds)
    deg = [sum(i in p for p in reds) for i in range(5)]
    triangles = [q for q in C(range(5),3) if all(p in reds for p in C(q,2))]
    for x in vectors(deg,budget15-5-min_A-cb):
        # x[j] >= red degree of j inside B follows from blue degree >=5.
        stats["mask/vector pairs after degrees and budget"] += 1
        # A red pair has <=4 common red neighbours in A: these form
        # a blue clique. Thus their blue columns together hit >=5 of A.
        if any(x[i]+x[j]<5 for i,j in reds):
            continue
        stats["after red-pair bounds"] += 1
        by_cb[cb] += 1
        # Every red triangle in B must hit all 9 vertices of A in blue.
        if any(sum(x[i] for i in q)<9 for q in triangles):
            continue
        stats["survivors"] += 1
        print("unexpected residual",mask,x)
print("15-vertex count:",dict(stats),"after pair bounds by blue edges of B:",dict(by_cb))
print("K4/AP5 residuals on 15:",stats["survivors"])
assert stats["survivors"] == 0
print("Contraction obstruction: every 9|4|12 gluing with all private cross edges red fails.")
```

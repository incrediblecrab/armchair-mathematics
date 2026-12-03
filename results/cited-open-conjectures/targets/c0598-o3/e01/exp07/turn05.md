```python
from itertools import combinations, islice, product
from pysat.card import CardEnc
from pysat.solvers import Solver

def mask(indices):
    return sum(1 << i for i in indices)

def closed(v, w):
    a, b = v
    x, y = w
    return a == x or bool(a & x) == bool(b & y)

def verify_path(P):
    assert len(set(P)) == len(P)
    for i, j in combinations(range(len(P)), 2):
        assert closed(P[i], P[j]) == (j == i + 1), (i, j, P[i], P[j])

def minimum_P5(d):
    x = (1 << d) - 1
    z = x << d
    y = (x ^ 1) | (1 << d)
    return [(x,x), (x,y), (y,z), (z,y), (z,x)]

def double_ended_path(d, r):
    # On r disjoint blocks, alternating blocks and bridges induce a
    # (2r-1)-vertex path in the intersection graph of the long coordinate.
    block = [((1 << d)-1) << (i*d) for i in range(r)]
    primary = [block[0]]
    for x, y in zip(block, block[1:]):
        bridge = (x ^ (x & -x)) | (y & -y)
        primary.extend([bridge, y])
    primary = [primary[0]] + primary + [primary[-1]]
    L = 2*r + 1
    chords = {(0,2), (L-3,L-1)}
    # Duplicating the ends introduces exactly two unwanted chords.
    assert all(bool(primary[i] & primary[j]) == (j == i+1 or (i,j) in chords)
               for i,j in combinations(range(L),2))

    # On [2d], disjointness is exactly the complement matching. Use two
    # whole complementary pairs and one orientation of each remaining pair.
    full = (1 << (2*d)) - 1
    reps = [1 | mask(s) for s in islice(combinations(range(1,2*d), d-1), L-2)]
    assert len(reps) == L-2
    aux = [None]*L
    aux[0], aux[2] = reps[0], full ^ reps[0]
    aux[L-3], aux[-1] = reps[1], full ^ reps[1]
    fresh = iter(reps[2:])
    aux = [next(fresh) if a is None else a for a in aux]
    assert all(bool(aux[i] & aux[j]) == ((i,j) not in chords)
               for i,j in combinations(range(L),2))
    P = list(zip(primary,aux))
    verify_path(P)
    verify_path([(b,a) for a,b in P])
    return L

def unsat(clauses):
    with Solver(bootstrap_with=clauses) as solver:
        return not solver.solve()

def cop_certificate(d):
    # With d+1 disjoint initial blocks and one common opposite label,
    # check that every safe start hits the common label and misses ALL blocks.
    blocks = list(range(1,d+2))
    common = d+2
    initial = CardEnc.atmost(blocks, bound=d, top_id=common).clauses
    for b in blocks:
        initial += [[b,common], [-b,-common]]   # opposite intersection statuses
    assert unsat(initial + [[-common]]) and unsat(initial + [blocks])

    # In a safe start T misses all blocks. Cop i replaces one member of T
    # by its private block element and copies the robber's opposite label U.
    # A cross-layer legal reply must match its hit on T to its hit on U.
    T = list(range(1,d+1))
    E = list(range(d+1,2*d+2))
    hitU = 2*d+2
    escape = CardEnc.atmost(T+E, bound=d, top_id=hitU).clauses
    escape += [[-t,hitU] for t in T] + [[-hitU]+T]
    for i,e in enumerate(E):
        S = [t for j,t in enumerate(T) if j != i % d] + [e]
        # Escaping this cop requires hit(S) != hit(U).
        escape += [[-hitU,-s] for s in S] + [[hitU]+S]
    assert unsat(escape)

    # Same-A replies: if B carries the blocks all moved cops copy A;
    # if A carries them an extra cop goes disjoint/disjoint to copy A.
    C = (1 << d)-1
    Cbar = C << d
    D = [C << (d*i) for i in range(d+1)]
    R = C << (d*(d+1))
    for h in range(1,d+1):
        U = ((1 << h)-1) | (((1 << (d-h))-1) << d)
        for i,b in enumerate(D):
            s = (R ^ (1 << (d*(d+1)+i%d))) | (b & -b)
            assert closed((b,C),(s,U)) and closed((C,b),(U,s))
        assert closed((D[0],C),(R,Cbar))

# When both block counts are small, use one cop on each arm of a cross:
# (A_i,B_1) and (A_1,B_j). Every robber hits some block on each side.
# Check the two central-block hit bits and the guaranteed hit on each arm.
for hitA1,hitB1 in product((False,True),repeat=2):
    central = hitA1 == hitB1
    armA = True == hitB1
    armB = hitA1 == True
    assert central or armA or armB

count = 0
for d in range(3,25):
    verify_path(minimum_P5(d))
    cop_certificate(d)
    for r in range(3,d+1):
        L = double_ended_path(d,r)
        count += 2
        assert L == 2*r+1
    assert d+2 <= 2*d-1

print("d=3..24: verified minimum P5s and",count,
      "oriented induced-path templates, lengths 7 through",2*24+1)
print("All 22 normalized large-ground cop certificates: initial violations UNSAT,",
      "cross-layer escapes UNSAT, both orientations' moves legal.")
print("General parameter: r=min(d,max(m//d,n//d)).",
      "If r=2 use P5; otherwise use P_(2r+1).")
print("If max(m//d,n//d)<=d: cross uses m//d+n//d-1 <= 2r-1 cops.",
      "Otherwise: d+2 <= 2r-1 cops for d>=3.")
```

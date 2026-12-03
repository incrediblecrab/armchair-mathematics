```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
from random import Random

# Screen ALL cyclic five-point complements using only pair-sum equalities.
# Translate a largest hole H into C. Unless there is a singleton witness
# mask (which forces a star), every candidate is a multi-witness hole
# of size <= |H| in one of the windows through H. Count their union
# without charging any duplicate. A bound <= 32 proves optimum surplus 0.
def coarse(n, C):
    C = tuple(C)
    T = [{(x-y) % n for y in C} for x in C]
    multi = []
    for k in range(1, 6):
        for J in combinations(range(5), k):
            shifts = set.intersection(*(T[j] for j in J))
            if len(shifts) >= 2:
                multi.append((tuple(C[j] for j in J), shifts))
    bounds = [1]*6
    for H, shifts in multi:
        k = len(H)
        candidates = {tuple(sorted((y+t) % n for y in h))
                      for h, _ in multi if len(h) <= k for t in shifts}
        bounds[k] = max(bounds[k], 1+len(candidates))
    return max(bounds), tuple(bounds[1:])

# The coarse bound is a pair-sum invariant: choose x in H. Every shift
# through H has form x-a, a in C; matching points y+x-a between two
# such windows just asks y-a = z-b. Within one window, all masks of
# cardinality >=2 are also determined by these same equal differences.
def orient(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

pairs = [tuple(q.count(i) for i in range(5))
         for q in combinations_with_replacement(range(5), 2)]
R = sorted({orient(tuple(i-j for i,j in zip(x,y))) for x,y in combinations(pairs,2)})
pos = {v:i for i,v in enumerate(R)}
images = [[pos[orient(tuple(v[i] for i in p))] for v in R]
          for p in permutations(range(5))]
V = [v[1:] for v in R]  # c0 = 0
P = 1009
rng = Random(54664)

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))

def ker(rows):
    A = [[x % P for x in row] for row in rows]
    piv = []
    for j in range(4):
        k = len(piv)
        h = next((h for h in range(k,len(A)) if A[h][j]), None)
        if h is None:
            continue
        A[k],A[h] = A[h],A[k]
        inv = pow(A[k][j],-1,P)
        A[k] = [(x*inv) % P for x in A[k]]
        for h in range(len(A)):
            if h != k and A[h][j]:
                a = A[h][j]
                A[h] = [(x-a*y) % P for x,y in zip(A[h],A[k])]
        piv.append(j)
    basis = []
    for j in set(range(4))-set(piv):
        x = [0]*4
        x[j] = 1
        for k,i in enumerate(piv):
            x[i] = -A[k][j] % P
        basis.append(x)
    return basis

def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in M[1:]])
               for i,a in enumerate(M[0]) if a)

visited = set()
types, passes, examples = Counter(), Counter(), defaultdict(list)
worst = defaultdict(lambda: (0,))
def record(n, x, zeros=None):
    C = (0,) + tuple(a % n for a in x)
    if len(set(C)) != 5:
        return
    if zeros is None:
        zeros = tuple(i for i,v in enumerate(V) if dot(v,C[1:]) % n == 0)
    if zeros in visited:
        return
    visited.update(tuple(sorted(p[i] for i in zeros)) for p in images)
    rank = 4-len(ker([V[i] for i in zeros]))
    u, details = coarse(n,C)
    types[rank] += 1
    if u > worst[rank][0]:
        worst[rank] = (u,n,C,details)
    if u > 32:
        passes[rank] += 1
        examples[rank].append((n,C,details))

# A relation row is a sum of <=2 directed incidence vectors, whose
# minors are totally unimodular. Hence every k-minor has magnitude
# <= 2^k. At rank four the normalized group order divides a nonzero
# determinant, and is <=16.
for n in range(5,17):
    for x in combinations(range(1,n),4):
        if gcd(n,*x) == 1:
            record(n,x)

# At smaller rank enumerate independent subsets of the vanishing
# relation vectors up to S5. For rows spanning W, g = gcd(maximal
# minors) annihilates the quotient of their saturated row lattice
# by their row lattice. Every original character of the saturation
# is therefore represented by dot(a,.)/g for some a mod g: a basis
# of a saturated lattice extends to one of Z^4. A separate mod-P
# character kills W and avoids all other relation vectors.
orbits = [()]
spaces = set()
for k in range(4):
    next_seen = set()
    children = []
    for J in orbits:
        rows = [V[i] for i in J]
        K = ker(rows)
        if len(K) != 4-k:
            continue
        inside = tuple(i for i,v in enumerate(V) if all(dot(z,v)%P == 0 for z in K))
        g = (reduce(gcd, (abs(det([[row[j] for j in cols] for row in rows]))
                           for cols in combinations(range(4),k))) if k else 1)
        assert 1 <= g <= 2**k
        if (inside,g) not in spaces:
            spaces.add((inside,g))
            outside = set(range(len(R)))-set(inside)
            while True:
                w = [rng.randrange(P) for z in K]
                d = [sum(a*z[j] for a,z in zip(w,K)) % P for j in range(4)]
                if all(dot(V[i],d)%P for i in outside):
                    break
            for a in product(range(g),repeat=4):
                z = tuple(i for i in inside if dot(V[i],a)%g == 0)
                if z not in visited:
                    record(P*g, tuple(P*u+g*v for u,v in zip(a,d)), z)
        if k < 3:
            for i in set(range(len(R)))-set(inside):
                L = tuple(sorted((*J,i)))
                if L not in next_seen:
                    children.append(L)
                    next_seen.update(tuple(sorted(p[j] for j in L)) for p in images)
    print("basis_rank", k, "basis_orbits", len(orbits), "next_orbits", len(children),
          "unlabeled_types_so_far", sum(types.values()), flush=True)
    orbits = children

print("R",len(R),"labeled_types",len(visited),"all_pair_sum_types_by_rank",sorted(types.items()),
      "coarse_bound_above_32",sorted(passes.items()),"worst",sorted(worst.items()),flush=True)
for k,L in sorted(examples.items()):
    print("rank",k,"surviving_patterns",len(L),"first_eight_(n,C,upper_by_largest_hole)",
          L[:8],flush=True)
```

```python
from itertools import combinations, combinations_with_replacement
from functools import cache
from collections import Counter
from math import comb
from sympy import Matrix

# Work over C. Coordinates (a,b1,...,b6) mean a*h - sum(bi*ei).
pts = [(i, i*i) for i in range(5)] + [(0, -1)]
assert all(Matrix([[1, x, y] for x, y in t]).det() != 0
           for t in combinations(pts, 3))
conic_det = Matrix([[1, x, y, x*x, x*y, y*y] for x, y in pts]).det()
assert conic_det != 0

def add(x, y): return tuple(a+b for a, b in zip(x, y))
def sub(x, y): return tuple(a-b for a, b in zip(x, y))
def mul(k, x): return tuple(k*a for a in x)
def dot(x, y): return x[0]*y[0] - sum(a*b for a, b in zip(x[1:], y[1:]))
def canon(x): return (x[0], *sorted(x[1:]))

H, Z = (3,1,1,1,1,1,1), (0,)*7
lines = ([(0, *(-int(i == j) for j in range(6))) for i in range(6)]
         + [(1, *(int(j in t) for j in range(6))) for t in combinations(range(6), 2)]
         + [(2, *(int(i != j) for j in range(6))) for i in range(6)])
assert len(set(lines)) == 27 and all(dot(L,L) == -1 and dot(L,H) == 1 for L in lines)
F = [sub(H,L) for L in lines]

def nef(x): return all(dot(x,L) >= 0 for L in lines)

@cache
def h0(x):
    if dot(x,H) < 0:
        return 0
    for L in lines:
        if dot(x,L) < 0:
            return h0(canon(sub(x,L)))
    t = dot(x,x) + dot(x,H)
    assert t % 2 == 0 and t >= 0
    return 1 + t//2

# Each distinct Picard class is tested once; repetitions of a pencil are allowed.
rep = {Z: ()}
for i, f in enumerate(F):
    rep[f] = (i,)
for i, j in combinations_with_replacement(range(27), 2):
    rep.setdefault(add(F[i], F[j]), (i,j))
print("conic determinant:", conic_det, "distinct A by pencil count:",
      sorted(Counter(map(len,rep.values())).items()))

for d in range(4,8):
    N = comb(d+3,3)
    omega = sorted(((a,b,c,d-a-b-c)
                    for a in range(d+1) for b in range(d-a+1)
                    for c in range(d-a-b+1) if b != d and c != d), reverse=True)
    assert len(omega) == N-2
    P, K = mul(d,H), mul(d-1,H)
    choices = [(A,sub(P,A)) for A in rep if nef(sub(P,A))]
    gaps, equal_types, best_types = Counter(), Counter(), {}
    witnesses = {}
    for (A,D),(B,E) in combinations_with_replacement(choices,2):
        n = dot(D,E)
        if n <= 0:
            continue
        g = h0(canon(sub(K,add(A,B))))
        r = N-n+g
        assert 3 <= r <= N and 0 <= g < n
        w = omega[r-3]  # paper's 1-based index r-2
        bound = w[0]*d*d + w[1]*d + w[2]
        gap = n-bound
        typ = tuple(sorted((len(rep[A]),len(rep[B]))))
        gaps[gap] += 1
        equal_types[typ] += int(gap == 0)
        best_types[typ] = max(best_types.get(typ,gap),gap)
        row = (gap,rep[A],rep[B],n,g,r,w,bound)
        for tag, keep in [('control',A == B == Z),
                          ('unequal_nonzero',A != B and Z not in (A,B)),
                          ('strict_deficit',gap < 0), ('hit',gap > 0)]:
            if keep and (tag not in witnesses or gap > witnesses[tag][0]):
                witnesses[tag] = row
    assert witnesses['control'][3:] == (3*d*d,3*d*d+comb(d,3)+2-N,
                                         comb(d,3)+2,(3,0,0,d-3),3*d*d)
    print("d, nef choices, unordered pairs, positive, equal, gap range:",
          d,len(choices),sum(gaps.values()),sum(v for k,v in gaps.items() if k>0),
          gaps[0],(min(gaps),max(gaps)))
    print("  (pencil counts, best gap, #equal):",
          [(k,best_types[k],equal_types[k]) for k in sorted(best_types)])
    print("  witnesses (gap, A indices, B indices, n, g, r, omega, H'):",
          witnesses)
```

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import isqrt
import sympy as s

# Check the inequalities needed to extend the sign-component computation
# through k=9 to ALL larger k. F is the excess negative square energy
# contributed by a squared singular value in the [-I,D;D',0] compression.
F = lambda u: u + (s.sqrt(1 + 4*u) - 1)/2
assert F(s.Rational(2, 3)) > 1
assert F(s.Rational(4, 3)) > 2
assert F(s.Rational(10, 7)) > 2
assert F(s.Rational(6, 7)) > s.Rational(7, 5)
# For an outsider joined to k-1 clique vertices, the induced graph is
# K_{k+1}-e. Its nontrivial negative root -b satisfies
# b^2+(k-2)b=2(k-1). For k>=6 this gives b>=sqrt(3).
assert 3 + 4*s.sqrt(3) < 10
# Exceptional sign components P3 and diamond cannot coexist with a second
# admissible sign component: respective lower bounds on its s- are 2 and 3.
assert 4 > 2*s.sqrt(2) + 1
assert (11-s.sqrt(17))/2 + 3 > 2*(1+s.sqrt(17))/2 + 1

print("All sign-component threshold comparisons passed.")

# Once the two components are cliques, s- >= p+q-2 and t<=min(p,q)-1
# force p=q=k. Any vertex adjacent to a core costs at least one more unit
# of s- by pinching, so there are no outsiders. Enumerate the remaining
# cross patterns, modulo row/column permutations (do not identify transpose).
# Centering C on both sides gives the compression [-I,D;D',-I].
# If 2||D||_F^2 >= 1 its excess s- is at least 1: a singular value >=1
# suffices alone, and otherwise the excess is exactly 2||D||_F^2.

def patterns(k):
    maps = [[sum(((a >> perm[j]) & 1) << j for j in range(k))
             for a in range(1 << k)] for perm in permutations(range(k))]
    for rows in combinations_with_replacement(range(1 << k), k):
        if not any(rows):
            continue
        if all(tuple(sorted(f[a] for a in rows)) >= rows for f in maps):
            yield rows

x = s.symbols("x")
H = 10**8
for k in (2, 3, 4):
    stats = Counter()
    direct = []
    minlower = None
    for rows in patterns(k):
        cols = tuple(sum(((a >> j) & 1) << i for i,a in enumerate(rows))
                     for j in range(k))
        r = [a.bit_count() for a in rows]
        c = [a.bit_count() for a in cols]
        e = sum(r)
        stats["connected orbits"] += 1
        # The equal-core budget gives (g-1)^2<1 and e/k<=g.
        if e >= 2*k:
            stats["cross count"] += 1
            continue
        if k == 4 and r == c == [1]*4:
            stats["4-matching"] += 1
            continue
        normnum = k*k*e - k*(sum(a*a for a in r)+sum(b*b for b in c)) + e*e
        if 2*normnum >= k*k:
            stats["centered compression"] += 1
            continue
        if not normnum:
            # All rows or all columns coincide: rank(A+I)<=3. A connected
            # noncomplete graph has lambda_n<=-sqrt(2) by induced P3.
            assert len(set(rows)) == 1 or len(set(cols)) == 1
            stats["rank <= 3"] += 1
            continue

        # Exact direct check on identical-neighborhood cells. Contrasts in
        # each cell have eigenvalue -1. Integer square roots give R bounds.
        cells = [[i for i in range(k) if rows[i] == a] for a in sorted(set(rows))]
        cells += [[k+j for j in range(k) if cols[j] == b] for b in sorted(set(cols))]
        def adj(i,j):
            if (i<k) == (j<k):
                return int(i != j)
            i,j = sorted((i,j))
            return (rows[i] >> (j-k)) & 1
        Q = s.Matrix([[sum(adj(B[0],j) for j in T) for T in cells] for B in cells])
        deg = [k-1+a for a in r+c]
        rl = sum(isqrt(H*H//(deg[i]*deg[j])) for j in range(2*k)
                 for i in range(j) if adj(i,j))
        P = s.Poly(Q.charpoly(x).as_expr(), x)
        # Exact isolation including multiplicities, restoring all contrasts.
        roots = [(a,b) for (a,b),m in P.intervals(eps=s.Rational(1,H*H))
                 for _ in range(m)] + [(-1,-1)]*(2*k-len(cells))
        roots.sort()
        tlo,thi = roots[-2]
        gap = s.Rational(rl,H)-1-thi
        assert gap > 0, (rows, cols, P, gap)
        lower = int(s.floor(10**6*gap))
        stats["direct exact"] += 1
        direct.append((rows,lower))
        minlower = lower if minlower is None else min(minlower,lower)
    print("k =",k,"orbit counts:",dict(stats),
          "direct (row masks, certified gap lower bound in millionths):",direct)

# General centered compression bound: rows not identical modulo constants
# give at least k-1 unequal unordered pairs. Each nonconstant integer
# difference has centered squared norm >=(k-1)/k, again by the pair formula.
# Thus ||D||_F^2 >= (1-1/k)^2, sufficient already at k=4.
assert 2*s.Rational(3,4)**2 > 1
print("Nonzero double-centered cross matrices excluded for every k >= 4.")
```

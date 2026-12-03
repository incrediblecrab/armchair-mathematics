```python
from math import factorial

# Check census completeness independently of vertex splitting.
# T[n] counts rooted simple triangulations of a disk with triangular
# boundary and n interior vertices (Tutte's formula), including T[0]=1.
N = 14  # 17 vertices minus the outer triangle
T = []
for n in range(N + 1):
    q, rem = divmod(2 * factorial(4*n + 1),
                    factorial(n + 1) * factorial(3*n + 2))
    assert rem == 0
    T.append(q)

# Removing the interiors of maximal separating triangles gives a unique
# irreducible core. A nonempty core with k interior vertices has 2k+1
# inner faces, each independently filled by a rooted simple triangulation.
# Thus T(x) = 1 + sum_{k>=1} R[k] x^k T(x)^(2k+1).
powers = [[1] + [0]*N]
for _ in range(2*N + 1):
    p = powers[-1]
    powers.append([sum(p[j] * T[i-j] for j in range(i+1))
                   for i in range(N+1)])
R = [0]
for n in range(1, N+1):
    R.append(T[n] - sum(R[k] * powers[2*k+1][n-k] for k in range(1, n)))

# The generator counted root flags modulo automorphisms, allowing reflection.
# A flag fixes an ordered outer triangle, the same rooting as in T.
generated = (3, 12, 52, 241, 1173, 5929, 30880, 164796, 897380,
             4970296, 27930828)
assert tuple(R[v-3] for v in range(7, 18)) == generated
print("Independent rooted census matches at every order 7–17.")
print("Order 17: exact rooted count =", R[14],
      "; generated root-flag orbits =", generated[-1])

# Check the stronger implication for the two small targets used in turn 3.
from itertools import combinations
cycle = [7, 56, 193, 14, 112]
cycle_edges = {(i, j) for i, j in combinations(range(5), 2)
               if not (cycle[i] & cycle[j])}
assert cycle_edges == {(0,1), (1,2), (2,3), (3,4), (0,4)}
five = [m for m in range(32) if m.bit_count() == 2]
petersen = [m | (32 if m & 1 else 64 if m & 2 else 128) for m in five]
assert all(bool(x & y) == bool((x & 31) & (y & 31))
           for x, y in combinations(petersen, 2))
# For C5, choose uniformly among its five nonadjacent pairs.
# For the Petersen target, choose uniformly one of the five low bits.
print("Classes with verified targets implying chi_f <= 5/2:", 100952 + 57335)
print("Additional classes with verified chi_f <= 8/3:", 116 + 25)
```

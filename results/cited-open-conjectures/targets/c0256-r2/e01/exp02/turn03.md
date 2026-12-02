```python
from collections import Counter
from itertools import combinations, product

# Close the two UNKNOWN queries for B=8. Both 121 cells and 120 cells
# require at least 64 odd cells, using the computed 56-even-cell cap.
# Proposition 2 caps the odd count at 64 for a putative counterexample.
B, D, Q = 8, 24, 6
T = D*Q

# Finite probe group Z_8 x Z_T. Selecting cell (g,t) selects all six
# points (g,6t+s). Any cube in this probe gives an allowed carry profile,
# so a cube-free cell mask must pull back to a cube-free probe set.
def add(x,y):
    return ((x[0]+y[0])%8, (x[1]+y[1])%T)

def mul(k,x):
    return (k*x[0]%8, k*x[1]%T)

def label(x):
    return (x[0],x[1]//Q)

odd = [1,3,5,7]
L1, L2, L3 = [2,6], [4], [0]

# If an even x and 2x are selected, the three odd entries z,z+x,z+2x
# cannot all be selected. At 64/96 odds their average sum of indicators
# is exactly two; hence each sum is two. Subtract the equation at z+x:
# 3x is a period of the odd indicator. Check that *every* possible
# selected even doubling pair forces the common period (0,3), by taking
# adjacent representatives x,y with the same input and double labels.
cases = 0
for g,t,c in product(range(0,8,2),range(D),range(2)):
    x = (g,Q*t+c*(Q//2))
    y = add(x,(0,1))
    assert label(x) == label(y) == (g,t)
    assert label(mul(2,x)) == label(mul(2,y)) == (2*g%8,(2*t+c)%D)
    assert add(mul(3,y),mul(-3,x)) == (0,3)
    cases += 1

# Combine the period and equality of indicators within each cell.
parent = list(range(T))
def root(i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]
        i = parent[i]
    return i
def join(i,j):
    parent[root(i)] = root(j)
for s in range(T):
    join(s,(s+3)%T)
    join(s,Q*(s//Q))
components = Counter(root(Q*t) for t in range(D))
possible_odds = {0}
for g in odd:
    for size in components.values():
        possible_odds |= {k+size for k in possible_odds}
print("doubling cases checked:",cases,"odd cell totals if 64/96 saturation forces periods:",
      sorted(possible_odds))
assert 64 not in possible_odds

# Thus at 64 odd cells there is no selected even doubling pair. Compute
# the exact marginal multiplicities needed to bound the even layers.
def marginal(src,h,dst):
    counts = Counter(label(mul(h,(g,s))) for g in src for s in range(T))
    assert set(counts) == set(product(dst,range(D)))
    v, = set(counts.values())
    return v
print("uniform per-target-cell multiplicities:",
      [marginal(*args) for args in [(odd,3,odd),(odd,2,L1),
                                     (L1,2,L2),(L2,2,L3),(L3,2,L3)]])

# x,2x,3x cannot all be selected for odd x. For even x, at most
# one of x,2x can be selected. Sum these inequalities by layer.
o = 64
feasible = [(a,b,c) for a,b,c in product(range(2*D+1),range(D+1),range(D+1))
            if 2*o + 2*a <= 2*4*D
            and a+2*b <= 2*D and b+c <= D and 2*c <= D]
cap = max(map(sum,feasible))
print("at 64 odd cells, upper bound on even cells:",cap,
      "maximizing layer counts:",[p for p in feasible if sum(p)==cap])
print("cell cap in the counterexample search:",max(63+56,64+cap))
assert max(63+56,64+cap) < 120

# Verify a sharp lower bound without the cell encoding: every cube in
# a mod-8 pullback would give an ordered generator triple here.
def cubes8(A):
    return sum(all(s%8 in A for s in (x+y,x+z,y+z,x+y+z))
               for x,y,z in product(A,repeat=3))
extremizers = [A for A in combinations(range(8),5) if cubes8(A)==0]
print("mod-8 equality witnesses:",extremizers,
      "ordered cubes in first witness:",cubes8(extremizers[0]))
```

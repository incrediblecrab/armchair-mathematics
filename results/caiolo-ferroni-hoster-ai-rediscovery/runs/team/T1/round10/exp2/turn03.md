```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb

# Count triples available to planes containing no long line. A plane
# containing a generator and an external point cuts out a row plus a column.
def fixed_incidence(cycle):
    pi = dict(zip(cycle, cycle[1:] + cycle[:1]))
    E = {(i,j) for i in range(5) for j in range(5)
         if i == 0 or j == 0 or i == j or j == pi[i]}
    rows = [frozenset(q for q in E if q[0] == i) for i in range(5)]
    cols = [frozenset(q for q in E if q[1] == j) for j in range(5)]
    long = [L for L in rows + cols if len(L) >= 3]
    fixed = {R | C for R in rows for C in cols
             if (len(R) >= 3 and C-R) or (len(C) >= 3 and R-C)}
    available = sum(not any(set(T) <= H for H in fixed)
                    for T in combinations(E,3))
    catenary = Counter()
    for H in fixed:
        lines = set()
        for a,b in combinations(H,2):
            line = next((L for L in long if a in L and b in L), frozenset((a,b)))
            assert line <= H
            lines.add(line)
        for L in lines:
            catenary[(1,len(L)-1,len(H)-len(L),16-len(H))] += len(L)
    return available, tuple(sorted(catenary.items())), tuple(sorted(Counter(map(len,fixed)).items()))

types = {fixed_incidence((0,)+tail) for tail in permutations(range(1,5))}
assert len(types) == 1
C, fixed_flags, fixed_planes = types.pop()
print("available triples", C, "fixed plane size histogram", fixed_planes)
print("fixed maximal flags",sum(c for _,c in fixed_flags))
assert C == 152

# The remaining catenary vector is sum_m [m(m-1) n_m] e_(1,1,m-2,16-m)
# for m=3,4,5. Thus n3=C-4u-10v, n4=u, n5=v specify it affinely.
# Dualization and passage to the flag h-vector are linear on catenary data.
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

ref = (939,2739629,228524284,2899653574,7598274942,3273957274)  # (14,1)
D4 = sub(ref,(938,2735557,228082716,2892703622,7576321534,3262773146))  # (15,1)
D5 = sub(ref,(934,2719309,226352732,2866253870,7495584810,3223138458))  # (14,2)
def gamma(u,v):
    return tuple(a+(14-u)*b+(1-v)*c for a,b,c in zip(ref,D4,D5))

vertices = [(0,0),(Q(C,4),0),(0,Q(C,10))]
cuts = [Q(0), Q(1,512), Q(1,32), Q(1,8), Q(1,2)]
def signed_row(g):
    return [(-1)**j * sum(a*(-y.numerator)**i*y.denominator**(5-i)
                           for i,a in enumerate(g))
            for j,y in enumerate(cuts)] + [g[-1]]

cert = [signed_row(gamma(u,v)) for u,v in vertices]
for vertex,row in zip(vertices,cert):
    print("vertex",tuple(map(str,vertex)),"signed cleared cut values, then leading coefficient",
          *map(str,row))
print("whole triangle lower bounds", *map(str,map(min,zip(*cert))))
assert all(x > 0 for row in cert for x in row)
```

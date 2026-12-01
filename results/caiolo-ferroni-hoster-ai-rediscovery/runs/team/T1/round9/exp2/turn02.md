```python
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod

# Exact Newton coefficients from the profile recursion in turn 1.
rows = {
    "0000": (456,15529,30026), "0001": (288,8861,16131),
    "0002": (81,2185,3724),    "0011": (143,4153,7301),
    "0012": (33,876,1473),     "0022": (6,156,258),
    "0111": (52,1461,2519),    "0112": (9,237,396),
    "0122": (1,26,43),         "1111": (11,301,511),
    "1112": (1,26,43)
}

# D/g1^2 is a weighted average of these pairwise ratios, with
# weights w_i*w_j*b_i*b_j when the Newton terms have weights w_i,w_j.
ratios = {}
for i,j in combinations_with_replacement(rows,2):
    a,b,c = rows[i]
    A,B,C = rows[j]
    ratios[i,j] = 1 - Fraction(2*(a*C+A*c), b*B)
lo,hi = min(ratios.values()), max(ratios.values())
print("pair count, sharp candidate bounds:",len(ratios),lo,hi)
print("lower equality rows:", [k for k,v in ratios.items() if v == lo])
print("upper equality rows:", [k for k,v in ratios.items() if v == hi])
print("linear margin 43*g1 - 13*(43*g0 + g2):",
      {i:43*b-13*(43*a+c) for i,(a,b,c) in rows.items()})

# Along m_i=3+n every term of a given orbit uses the same Newton basis
# polynomial. Compute the exact highest-degree diagonal gamma row.
degree = max(sum(map(int,s)) for s in rows)
leading = [Fraction(0)]*3
for s,row in rows.items():
    e = tuple(map(int,s))
    if sum(e) == degree:
        w = Fraction(len(set(permutations(e))), prod(factorial(k) for k in e))
        for j in range(3):
            leading[j] += w*row[j]
a,b,c = leading
print("diagonal degree, leading gamma, limiting relative D:",
      degree,tuple(leading),1-4*a*c/b**2)
assert 1-4*a*c/b**2 == lo
a,b,c = rows["0000"]
assert 1-Fraction(4*a*c,b*b) == hi
print("base H* ascending:", (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a))
```

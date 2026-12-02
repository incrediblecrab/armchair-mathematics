```python
from collections import Counter
from itertools import combinations, permutations
from math import comb

r, n = 6, 10
m, d = r - 1, (r - 1) // 2

def mask(points):
    return sum(1 << e for e in points)

blocks = [mask(range(7)), mask([0,1,2,7,8,9]), mask([3,4,5,7,8,9])]
assert all((a & b).bit_count() < m for a, b in combinations(blocks, 2))
subsets = [[mask(T) for T in combinations(range(n), j)] for j in range(m+1)]
hyp = blocks + [F for F in subsets[m] if not any(F & B == F for B in blocks)]
assert all(sum(F & B == F for B in hyp) == 1 for F in subsets[m])
profile = Counter(B.bit_count() for B in hyp)

# Literal QH*=C on this nonuniform lattice, without assuming the tail formula.
top = (1 << n) - 1
levels = subsets[:m] + [hyp, [top]]
H = {top: [1]}
for j in reversed(range(r)):
    for F in levels[j]:
        h = [0] * (r-j+1)
        h[-1] = (-1)**(r-j)
        for k in range(j+1, r+1):
            gap = k-j
            for G in levels[k]:
                if F & G != F:
                    continue
                for a, c in enumerate(H[G]):
                    for b in range(gap+1):
                        h[a+b] -= (-1)**gap * c
        assert h[-1] == 0
        H[F] = h[:-1]
hstar = H[0]
res = hstar.copy()
gamma = []
for k in range(d+1):
    g = res[k]
    gamma.append(g)
    for j in range(m-2*k+1):
        res[k+j] -= g * comb(m-2*k,j)
assert not any(res)

# Full-allowed-descent refinements b_i = p^{[m-1]}_{m-1,i-1}.
b = [[0]*(d+1) for _ in range(m)]
for w in permutations(range(1,m+1)):
    desc = [j for j in range(m-1) if w[j] > w[j+1]]
    if all(v-u != 1 for u,v in zip(desc,desc[1:])):
        b[w[0]-1][len(desc)] += 1

# Normalizing Prop. 6.10 and summing in the opposite order gives
# G(t) = sum_i (1 - (m falling i)/(t falling i)) b_i.
# Substitution into the paving tail mixture predicts these integer weights.
weights = [sum(count*comb(s-i,m-i) for s,count in profile.items())
           - comb(n-i,m-i) for i in range(1,m+1)]
pred = [sum(w*row[k] for w,row in zip(weights,b)) for k in range(d+1)]
assert pred == gamma and min(weights) > 0
print("hyperplane counts", sorted(profile.items()))
print("b_i in ascending z degree", b)
print("weights", weights)
print("Gamma via QH*=C and refined mixture", gamma)
print("H* via QH*=C", hstar)
```

```python
from functools import cache
from math import comb, factorial
from fractions import Fraction

# Test whether the growing-q crossover depends on which half of PG(4,q)
# is retained. For nonsaturated flags, fix the actual distinguished labels
# (at most two of either color). Their total d is all that matters when
# the rational subspaces meet the two supporting planes generically.
#
# Count these model flags exactly as Gaussian polynomials, marking whether
# their rational projection visits rank one. This separates the leading
# contributions weighted by the retained density p from those weighted by 1.
@cache
def gaussian(q, a, b):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return gaussian(q,a-1,b-1) + q**b * gaussian(q,a-1,b)

def flag_model(q,d):
    # State: last rational dimension, number of labels seen, rank mask,
    # and whether a rational point has occurred. Identities of seen labels
    # are counted by the transition multiplicity.
    states = {(0,0,0,False):1}
    for r in range(1,5):
        nxt = states.copy()
        for (s,k,mask,point), ways in states.items():
            for newk in range(k,d+1):
                t = r-newk
                if s <= t <= 4:
                    key = (t,newk,mask | (1 << (r-1)),point or t == 1)
                    nxt[key] = (nxt.get(key,0) + ways * comb(d-k,newk-k)
                                * gaussian(q,5-s,t-s))
        states = nxt
    alpha = [[0,0] for _ in range(16)]
    for (_,k,mask,point),ways in states.items():
        if k == d:
            alpha[mask][int(point)] += ways
    return alpha

gamma_masks = ((15,), (14,13,11), (10,))
def weights(targets):
    return [sum((-1)**((target^mask).bit_count()) for target in targets
                if mask & target == mask) for mask in range(16)]
weights3 = list(map(weights,gamma_masks))

def powers(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# (degree, leading coefficient without a point, leading coefficient with
# a point). Multiply the last component by p. Also compute the *largest*
# degree of any individual contributing flag count, before cancellation:
# an O(1/q) fraction of exceptional rational flags must remain negligible.
for d in range(5):
    alphas = [flag_model(q,d) for q in range(14)]
    print("distinguished labels", d)
    for name,w in zip("ABC",weights3):
        terms = [powers([alpha[mask][j] for alpha in alphas])
                 for mask in range(16) if w[mask] for j in (0,1)]
        maxdegree = max(i for row in terms for i,v in enumerate(row) if v)
        cols = [powers([sum(w[t]*alpha[t][j] for t in range(16))
                        for alpha in alphas]) for j in (0,1)]
        degree = max(i for row in cols for i,v in enumerate(row) if v)
        assert degree == maxdegree and degree <= 10
        lead = tuple(Fraction(row[degree],factorial(degree)) for row in cols)
        print(name, "degree",degree,"leading (density-free, density-weighted)",lead)

# Independent upper bound for all flags whose rational projection contains
# an entire supporting plane at a proper step. Enumerate dimension patterns;
# overcount by allowing arbitrary old subspaces below the terminal S, but
# require the FIRST saturation dimension to be >=3. Fix the saturated
# color (P); Q cannot also saturate before the rank-five top.
def saturated_upper(q,i,j):
    total = 0
    # i,j are the numbers of distinguished P,Q labels. After saturation,
    # the full P-label set contributes zero to the rank and no choices.
    def visit(s,k,l,sat,last,pattern,weight):
        nonlocal total
        if sat and l == j:
            # S contains P, so choose it in V/P. Count rational flags
            # below S backwards, allowing more than just the feasible ones.
            num = gaussian(q,2,s-3)
            for a,b in zip(pattern,pattern[1:]):
                num *= gaussian(q,b,a)
            total += weight*num
        for t in range(s,5):
            for ll in range(l,j+1):
                for kk in range(k,i+1):
                    for newsat in ((True,) if sat else (False,True)):
                        if newsat and (t<3 or kk != i or k != i):
                            continue
                        r = t+ll+(0 if newsat else kk)
                        if not last < r <= 4:
                            continue
                        visit(t,kk,ll,newsat,r,pattern+(t,),
                              weight*comb(i-k,kk-k)*comb(j-l,ll-l))
    visit(0,0,0,False,0,(0,),1)
    return total

for i in range(3):
    for j in range(i,3):
        col = powers([saturated_upper(q,i,j)+saturated_upper(q,j,i)
                      for q in range(14)])
        degree = max((k for k,v in enumerate(col) if v),default=-1)
        # Compare with the smallest leading degree among A,B,C.
        assert degree < (8,8,7,4,0)[i+j]
        print("saturation bound i,j,degree (-1 means impossible):",i,j,degree)
```

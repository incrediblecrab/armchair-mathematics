```python
from itertools import product
from functools import cache
from collections import Counter
from fractions import Fraction
from math import factorial, prod

# No output symmetry. The flip-averaged activity satisfies Qx=8, where
# Q is the sum of all 120 transpositions on words with sorted pairs.
# Determine exactly which Fourier components of the ORDER of one fixed
# matching can occur. A slot type g can vary only through content-zero
# S16 constituents in Ind_{S2 wr S8}^{S16}(inflated g).
@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(min(n,bound),0,-1)
                 for p in parts(n-i,i))

@cache
def char(lam, mu):
    if not mu:
        return int(not lam)
    r = len(lam)
    beta = tuple(lam[i]+r-1-i for i in range(r))
    k = mu[0]
    ans = 0
    for i,b in enumerate(beta):
        t = b-k
        if t < 0 or t in beta:
            continue
        moved = sorted(beta[:i]+(t,)+beta[i+1:], reverse=True)
        nu = tuple(v for j,a in enumerate(moved) if (v:=a-r+1+j)>0)
        ans += (-1)**sum(t<a<b for a in beta)*char(nu,mu[1:])
    return ans

def content(p):
    return sum(a*(a-1)//2-i*a for i,a in enumerate(p))

def z(mu):
    return prod(k**v*factorial(v) for k,v in Counter(mu).items())

D = parts(8,8)
Z = [p for p in parts(16,16) if content(p)==0]
@cache
def lifted_types(mu):
    counts = Counter()
    for flips in product((0,1), repeat=len(mu)):
        cyc = []
        for k,b in zip(mu,flips):
            cyc.extend((2*k,) if b else (k,k))
        counts[tuple(sorted(cyc,reverse=True))] += 1
    return counts

def flip_average(lam,mu):
    return Fraction(sum(v*char(lam,c) for c,v in lifted_types(mu).items()),2**len(mu))

avg = {(lam,mu):flip_average(lam,mu) for lam in Z for mu in D}
allowed, missing = [], []
print("content-zero partitions:",Z)
for g in D:
    row = {lam:sum(Fraction(char(g,mu),z(mu))*avg[lam,mu] for mu in D) for lam in Z}
    assert all(v>=0 and v.denominator==1 for v in row.values())
    supp = [(lam,int(v)) for lam,v in row.items() if v]
    (allowed if supp else missing).append(g)
    print("slot type",g,"dimension",char(g,(1,)*8),"zero-content multiplicities",supp)
print("missing slot types:",missing)
print("order-fiber dimension retained, of 40320:",
      sum(char(g,(1,)*8)**2 for g in set(allowed)|{(8,)}))

# Exact local consequence of missing components: any integer combination
# of conjugacy-class sums supported on them gives a convolution constraint
# on the binary activity within EACH matching, not just on its average.
# Also test whether all orderings necessarily have equal activity mod p:
# integral central projector onto the retained subspace, without assuming
# invariance under any permutation of the slots.
from math import gcd
from functools import reduce
keep = set(allowed)|{(8,)}
P = {mu:sum(char(g,(1,)*8)*char(g,mu) for g in keep) for mu in D}
div = reduce(gcd,[factorial(8), *P.values()])
print("reduced projector denominator:",factorial(8)//div)
print("projector class coefficients:",[(mu,P[mu]//div) for mu in D])
```

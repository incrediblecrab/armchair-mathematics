```python
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import prod

B = [tuple(int(c)-1 for c in s)
     for s in "123 124 135 156 146 236 256 245 345 346".split()]
# When only OTHER child weights are increased from 1, the chance of
# using i in a random weighted top monomial remains <= 1/2. Certificate
# by coefficientwise expansion in the nonnegative weight increments.
for i in range(6):
    for k in range(6):
        for A in combinations(set(range(6))-{i}, k):
            containing = [b for b in B if set(A) <= set(b)]
            assert 2*sum(i in b for b in containing) <= len(containing)

# M[j]: number of top monomials; I[j]: maximum number hit by a single
# coordinate. Bottom gate 0 = three-bit majority; gate 1 = six-bit cubic.
M, I = [1,10], [1,5]
for h in range(1,7):
    N = 6**h
    newM, newI = [], []
    for j in range(N+1):
        u,r = divmod(j,6)
        ix = [u+(i<r) for i in range(6)]
        v = [M[k] for k in ix]
        w = [prod(v[i] for i in b) for b in B]
        m = sum(w)
        hit = max(sum(z for b,z in zip(B,w) if i in b)//v[i]*I[ix[i]]
                  for i in range(6))
        newM.append(m)
        newI.append(hit)
    M,I = newM,newI
    s = 2**h
    assert all(s*b <= (s+9)*a for a,b in zip(M,M[1:]))
    assert all((s+9)*i <= 10*m for i,m in zip(I,M))
    assert M[-1] == M[0] * 10**(3**h)

    # Every root query costs 1. In either branch at least M[j]-I[j]
    # top monomials survive, still at the original degree. Hence this
    # lower bound for ANY nonnegative amortization potential monotone in M.
    V = []
    for j,m in enumerate(M):
        t = bisect_right(M,m-I[j])-1
        assert t<j
        V.append(max(V[-1] if V else 0, 1+(V[t] if t>=0 else 0)))
    print("degree",3**(h+1),"bits at all-high endpoint",6**(h+1),
          "forced potential",V[-1],"potential/degree",Fraction(V[-1],3**(h+1)))
```

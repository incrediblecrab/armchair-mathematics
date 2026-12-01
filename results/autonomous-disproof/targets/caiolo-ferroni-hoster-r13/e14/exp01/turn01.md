```python
from math import comb, factorial, sqrt
from fractions import Fraction
import numpy as np

# Y_i = 1 - min_i of independent U[0,1] keys, so Y_i is a block
# maximum. An ascent of the original labels is a descent of the Y's.
# D[j], T[j]: counts of prefix permutations with last maximum among
# the first j keys, ending in an ordinary comparison, or either type.
# Pack coefficients of z in base 2^160; the largest prefix here has
# 27 keys, and even 2^29 * 27! is less than this base.
B = 160
mask = (1 << B) - 1
def walk(R, visit):
    def rec(d, excess, D, T):
        if len(d) == R:
            visit(d, T)
            return
        L = len(T)-1
        for a in range(1, 6-excess):
            U, V = [0]*a, [0]*a
            u = v = 0
            for j in range(a,L+a+1):
                w = factorial(a)*comb(j-1,a-1)
                u += w*T[j-a]
                v += w*(T[j-a]+((D[L]-D[j-a]) << B))
                U.append(u); V.append(v)
            rec(d+(a,), excess+a-1, U, V)
    for a in range(1,6):
        arr = [0]*a+[factorial(a)]
        rec((a,),a-1,arr,arr)

def weights(T):
    L = len(T)-1
    # After multiplying the probability polynomial by L! C(m+L,L),
    # the coefficient of C(m-2,k) is W_k, by Vandermonde's identity.
    return [sum(comb(j+1,k+1)*T[j] for j in range(k,L+1))
            for k in range(L+1)]

def unpack(w,h):
    return [(w >> (B*i)) & mask for i in range(h+1)]

def dyadic(a,b):
    low, high = a**.7*b**.3, a**.3*b**.7
    q = 1
    while int(low*q)+1 >= high*q:
        q *= 2
    return Fraction(int(low*q)+1,q)

for r in range(5,13):
    h = (r-1)//2
    lo = [0.]*(h-1); hi = [float('inf')]*(h-1)
    polys = []
    bad = []
    def visit(d,T):
        for k,w in enumerate(weights(T)):
            c = unpack(w,h)
            polys.append(c)
            roots = np.roots([float(v) for v in reversed(c)])
            if any(abs(x.imag)>1e-8 or x.real>=0 for x in roots):
                if len(bad)<2: bad.append((d,k,c))
                continue
            t = sorted(-x.real for x in roots)
            for i in range(h-1):
                lo[i]=max(lo[i],t[i]); hi[i]=min(hi[i],t[i+1])
    walk(r-1,visit)
    if bad or any(a>=b for a,b in zip(lo,hi)):
        print(r,'basis obstruction (not a profile obstruction)',bad,list(zip(lo,hi)),flush=True)
        continue
    pts = [dyadic(a,b) for a,b in zip(lo,hi)]
    evals = [[(-p.numerator)**i*p.denominator**(h-i) for i in range(h+1)] for p in pts]
    minima = [min((-1)**j*sum(a*b for a,b in zip(E,c)) for c in polys)
              for j,E in enumerate(evals,1)]
    assert all(minima) and min(minima)>0 and all(c[0]>0 and c[h]>0 for c in polys)
    print(r,'prefixes',comb(r+3,4),'basis polynomials',len(polys),
          'separators',','.join(map(str,pts)),'min signed numerators',minima,flush=True)
```

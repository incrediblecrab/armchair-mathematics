```python
from fractions import Fraction as F
from math import prod
from itertools import pairwise
from sympy import Poly, Symbol, ZZ

# Test an all-rank representation for PG(r-1,q). For s=1/q use letter
# weights p_i=(1-s)s^(i-1). A transition from j to i has weight
# x if j<i, 1 if j>i, and 1+x if j=i. Track the final letter.
#
# For the first m letters the word series W_m(t), including the empty
# word, satisfies W_m=(1-x)/(B_m-x), B_m=prod_i(1-p_i*t)/(1-p_i*x*t).
# Thus B_m(t)=B_infty(t)/B_infty(s^m*t), and [t^n]W_m is polynomial
# of degree <=n in u=s^m. Interpolate at u=0 to test the infinite-word
# polynomial EXACTLY against H_n/[n]_q! from the signed kernel.

def words(q, m, N):
    if not m:
        return [[1]] + [[0]*n for n in range(1,N+1)]
    weights = [(q-1)*q**(m-i) for i in range(1,m+1)]  # q^m p_i
    states = [[w] for w in weights]
    results = [[1]]
    for n in range(1,N+1):
        total = list(map(sum, zip(*states)))
        assert total == total[::-1]
        results.append(total)
        if n == N:
            break
        below, new = [0]*n, []
        for v,w in zip(states,weights):
            upper = [a-b for a,b in zip(total,below)]
            below = [a+b for a,b in zip(below,v)]
            new.append([w*(a+b) for a,b in zip(upper+[0],[0]+below)])
        states = new
    return results

def kernel(q,N):
    H, C, row = [[1]], [[1],[1]], [1]
    for n in range(1,N+1):
        row = [1]+[row[j-1]+q**j*row[j] for j in range(1,n)]+[1]
        if n>1:
            a = C[-1]
            C.append([u-v for u,v in zip([0]+[q**(n-1)*c for c in a],a+[0])])
        h = [0]*n
        for j in range(1,n+1):
            for i,c in enumerate(C[j]):
                for k,v in enumerate(H[n-j]):
                    h[i+k] += row[j]*c*v
        H.append(h)
    return H

x = Symbol("x")
for q,N in [(2,24),(3,16),(4,16),(7,12)]:
    nodes = [F(1,q**m) for m in range(N+1)]
    W = [words(q,m,N) for m in range(N+1)]
    H = kernel(q,N)
    fac = 1
    for n in range(1,N+1):
        fac *= (q**n-1)//(q-1)
        co = [fac*prod(nodes[j]/(nodes[j]-nodes[m])
                       for j in range(n+1) if j!=m)/q**(m*n)
              for m in range(n+1)]
        recovered = [sum(co[m]*W[m][n][k] for m in range(n+1)) for k in range(n)]
        assert recovered == H[n]
        if (q,n)==(2,5):
            p = Poly.from_list(H[n][::-1],x,domain=ZZ).sqf_part()
            st = p.sturm()
            def signs(v):
                return [int(a>0)*2-1 for a in map(int,v) if a]
            # Use SymPy sign before conversion, since Sturm entries are rational.
            a = signs([(v.LC()*(-1)**v.degree()).as_numer_denom()[0] for v in st])
            b = signs([v.eval(0).as_numer_denom()[0] for v in st])
            print("r=5 q=2 H ascending",H[n],"Sturm endpoint signs",a,b,
                  "variations",sum(u!=v for u,v in pairwise(a)),
                  sum(u!=v for u,v in pairwise(b)),flush=True)
    print("q",q,"word-model extrapolation agrees coefficientwise with signed kernel",
          "at every rank 1 through",N,flush=True)
```

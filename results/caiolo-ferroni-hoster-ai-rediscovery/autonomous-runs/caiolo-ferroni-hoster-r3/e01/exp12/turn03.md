```python
from math import comb, factorial, cos, pi
from fractions import Fraction
from time import monotonic

# Certify an entire large-field tail for each rank, with an explicit cutoff.
# The subspace flag-f numbers are Gaussian multinomials, hence flag-h(D)
# counts permutations with Des=D weighted by q^inv. Complementing values
# in Theorem 4.9 gives R_n = sum_S u^(inv-|S|) z^|S| over permutations
# with stable descent set S contained in [n-2].
N, L = 80, 100
width = (factorial(N).bit_length()+7)//8
B = 8*width
mask = (1 << (B*(L+1))) - 1
start = monotonic()

def shift(a, i):
    return ((a << (B*i)) & mask) if a and i <= L else 0

def unpack(v):
    raw = v.to_bytes(width*(L+1), 'little')
    return [int.from_bytes(raw[i:i+width], 'little')
            for i in range(0,len(raw),width)]

def cutoffs(n, packed):
    d = (n-1)//2
    A = [unpack(v) for v in packed]
    assert [a[0] for a in A] == [comb(n-1-k,k) for k in range(d+1)]
    Q = 2
    for i in range(1,d):
        # Float proposes a separator only; all sign decisions are exact.
        site = Fraction(1/(4*cos(pi*(i+0.5)/n)**2)).limit_denominator(65536)
        a,b = site.numerator,site.denominator
        weights = [(-a)**k*b**(d-k)*(-1)**i for k in range(d+1)]
        C = [sum(w*y for w,y in zip(weights,col)) for col in zip(*A)]
        assert C[0] > 0
        # The omitted terms of (-1)^i b^d R_n(u,-a/b) are bounded in
        # absolute value by M*u^(L+1) on [0,1]; there are <= n! permutations.
        M = factorial(n)*max(a,b)**d
        while True:
            s = 0
            for c in C:
                s = Q*s+c
                if s<=0:
                    break
            else:
                if Q*s > M:
                    break
            Q *= 2
        # For t=Qu, positive prefix sums of coefficients of the lower
        # polynomial at t=1 imply positivity on [0,1] by Abel summation.
    return Q

# A[i] counts permutations starting with i+1 whose first step is an
# ascent; T[i] counts all permissible permutations starting with i+1.
# At n=2 the final step must be an ascent.
A = [[1],[0]]
T = [[1],[0]]
qs = [2,2]
for n in range(3,N+1):
    d = (n-1)//2
    e = len(T[0])
    prefix = [sum(row[k] for row in A) for k in range(e)]
    suffix = [0]*e
    newA, newT = [None]*n, [None]*n
    for i in reversed(range(n)):
        if i<n-1:
            suffix = [v+w for v,w in zip(suffix,T[i])]
            prefix = [v-w for v,w in zip(prefix,A[i])]
        ar = [shift(v,i) for v in suffix]+[0]*(d+1-e)
        tr = ar.copy()
        if i:
            for k in range(min(d,e)):
                tr[k+1] += shift(prefix[k],i-1)
            if e>d:
                assert prefix[d] == 0
        newA[i],newT[i] = ar,tr
    A,T = newA,newT
    Q = cutoffs(n,[sum(row[k] for row in T) for k in range(d+1)])
    qs.append(Q)
    if n%8==0 or n==N:
        print("ranks",n-7,"through",n,": sufficient q cutoffs",qs[n-8:n],
              "; elapsed seconds",round(monotonic()-start,1),flush=True)
print("All ranks 1..",N,"certified for every real q >=",max(qs),
      "; cutoff histogram",{q:qs.count(q) for q in sorted(set(qs))},flush=True)
```

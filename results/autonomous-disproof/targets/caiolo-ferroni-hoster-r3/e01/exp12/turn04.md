```python
from math import comb, factorial, cos, pi
from fractions import Fraction
from time import monotonic

# Certify a large-field tail uniformly, so only finitely many prime powers
# remain at each rank. Pack exact nonnegative coefficients in base 2^B.
N, L = 80, 100
width = (factorial(N).bit_length() + 7)//8
B = 8*width
mask = (1 << (B*(L+1))) - 1
start = monotonic()

def shift(a, i):
    return ((a << (B*i)) & mask) if a and i <= L else 0

def unpack(v):
    raw = v.to_bytes(width*(L+1), "little")
    return [int.from_bytes(raw[i:i+width], "little")
            for i in range(0,len(raw),width)]

def cutoff(n, packed):
    d = (n-1)//2
    A = [unpack(v) for v in packed]
    assert [a[0] for a in A] == [comb(n-1-k,k) for k in range(d+1)]
    cols = list(zip(*A))
    Q = 2
    for i in range(1,d):
        # A proposed separator for two adjacent roots of the path polynomial.
        # Only the ensuing exact integer sign checks are used as evidence.
        site = Fraction(1/(4*cos(pi*(i+0.5)/n)**2)).limit_denominator(65536)
        a,b = site.numerator,site.denominator
        weights = [(-1)**i*(-a)**k*b**(d-k) for k in range(d+1)]
        C = [sum(w*y for w,y in zip(weights,col)) for col in cols]
        assert C[0] > 0
        # The omitted permutations contribute at most M*u^(L+1) on [0,1].
        M = factorial(n)*max(a,b)**d if comb(n,2)>L else 0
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
        # All prefix sums of coefficients of the lower bound in t=Q*u
        # are positive at t=1, including the final term -M*u^(L+1).
        # Abel summation gives strict positivity throughout [0,1/Q].
    return Q

# By the Gaussian multinomial flag count and inclusion-exclusion, flag-h(D)
# counts permutations with descent set D, weighted by q^inv. Complementing
# values in Theorem 4.9 makes the weight of an eligible permutation in R_n
# equal to u^(inv-des) z^des, with stable Des contained in [n-2].
# T[i] refines by first value i+1; A[i] also requires an initial ascent.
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
    Q = cutoff(n,[sum(row[k] for row in T) for k in range(d+1)])
    qs.append(Q)
    if n%8==0:
        print("ranks",n-7,"through",n,"sufficient field sizes =",qs[-8:],
              "cumulative max =",max(qs),"seconds =",round(monotonic()-start,1),
              flush=True)
print("All ranks 1..",N,"certified for every real q >=",max(qs),flush=True)
```

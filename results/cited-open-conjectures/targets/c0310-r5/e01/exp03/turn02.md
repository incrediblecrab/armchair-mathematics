```python
from math import comb, factorial, prod

# Certify whole infinite gap tails, in all degrees, by pairing adjacent
# terms in the same signed last-column expansion as in the finite sweep.
R = 16
facts = [factorial(i) for i in range((R-1)**2 + 2)]

def monomial_coefficients(values):
    v = values[:]
    newton = []
    while v:
        q, rem = divmod(v[0], facts[len(newton)])
        assert rem == 0
        newton.append(q)
        v = [b-a for a,b in zip(v,v[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        p = [newton[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

samples = {}
for t in range((R-1)**2+2):
    v = [prod(h+(n+1-h)*t for h in range(1,n+1)) for n in range(2*R-1)]
    A = [[v[i+j] for j in range(R-1)] +
         [int(i == j) for j in range(R+1)] for i in range(R+1)]
    prev = 1
    for p in range(R-1):
        pivot = A[p][p]
        assert pivot > 0
        for i in range(p+1,R+1):
            u = A[i][p]
            for j in range(p+1,2*R):
                A[i][j] = (pivot*A[i][j]-u*A[p][j]) // prev
        prev = pivot
        r = p+2
        for e in (0,1):
            s = r-1+e
            for pos,i in enumerate([*range(r-1),s]):
                degree = (r-1)**2+e-i
                if t <= degree:
                    unsigned = (-1)**(pos+r-1)*A[s][R-1+i]
                    samples.setdefault((r,e,i),[]).append(unsigned)

# From (8.4), with u=t/(1+t)^2, pair the h and n+1-h factors:
# m_n = n! (1+t)^n prod_{h<=floor(n/2)} (1+d(n,h)u),
# d(n,h)=(n+1-2h)^2/(h*(n+1-h)). At fixed h this increases with n:
# it equals x/h+h/x-2 for x=n+1-h >= h.
# An extra pair also has nonnegative weight. Thus
# m_{n+1} >=coeff (n+1)(1+t)m_n: after subtraction each term is a
# nonnegative multiple of t^k(1+t)^(n+1-2k).
def times_binomial(p,d):
    q = [0]*(len(p)+d)
    for j in range(d+1):
        b = comb(d,j)
        for k,x in enumerate(p):
            q[k+j] += b*x
    return q

print("r e first_certified_gap bottleneck_(negative_row,positive_row,degree)",flush=True)
for r in range(2,R+1):
    for e in (0,1):
        I = [*range(r-1),r-1+e]
        co = {i:monomial_coefficients(samples[r,e,i]) for i in I}
        assert all(p == p[::-1] and min(p)>0 for p in co.values())
        cutoff, witness = 2, None
        for pos in range(r-2,-1,-2):
            i, j = I[pos:pos+2]  # negative cofactor followed by positive
            d = j-i
            denom = times_binomial(co[j],d)
            numer = co[i]
            assert len(denom) == len(numer)
            k = 0
            for h in range(1,len(numer)):
                if numer[h]*denom[k] > numer[k]*denom[h]:
                    k = h
            # For N=r-1+g, m_{N+j} >=coeff factor(g)*(1+t)^d*m_{N+i}.
            # Check every coefficient of factor(g)*(1+t)^d*co[j]-co[i].
            def factor(g):
                return prod(r-1+g+i+h for h in range(1,d+1))
            lo,hi = 1,2
            while factor(hi)*denom[k] < numer[k]:
                hi *= 2
            while hi-lo>1:
                mid = (lo+hi)//2
                if factor(mid)*denom[k] >= numer[k]:
                    hi = mid
                else:
                    lo = mid
            assert all(factor(hi)*a >= b for a,b in zip(denom,numer))
            if hi > cutoff:
                cutoff,witness = hi,(i,j,k)
        print(r,e,cutoff,witness,flush=True)
```

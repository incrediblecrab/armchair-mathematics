```python
from itertools import permutations
from math import prod

p = 1009

def chamber_weight(order, x):
    s, den = 0, 1
    for j in order:
        s += x[j]
        den = den*s % p
    return prod(x) * pow(den, -1, p) % p

def determinant(A):
    A = [r[:] for r in A]
    det = 1
    for j in range(len(A)):
        i = next((i for i in range(j,len(A)) if A[i][j]), None)
        if i is None: return 0
        if i != j:
            A[i], A[j] = A[j], A[i]
            det = -det
        pivot = A[j][j]
        det = det*pivot % p
        inv = pow(pivot,-1,p)
        for i in range(j+1,len(A)):
            c = A[i][j]*inv % p
            if c:
                for k in range(j+1,len(A)):
                    A[i][k] = (A[i][k]-c*A[j][k]) % p
                A[i][j] = 0
    return det

for n in (4,5):
    perms = list(permutations(range(n)))
    # Scalar chamber evaluation at u_j=v=1, |b|=binom(n,2).
    # If invertible, tensoring with the mark-coordinate identity is
    # injective on the entire space of compatible chamber functionals.
    A = [[chamber_weight(pi, tuple(1+j for j in b)) for pi in perms]
         for b in perms]
    print("n", n, "B", n*(n-1)//2, "size",len(A),
          "determinant mod",p,determinant(A),flush=True)

    # Verify the local flux formula used to transport the two-mark moments.
    # Integrate d/ds_j [s_j^{x_j}(s_j^h-1)] on a permutation chamber.
    # Each internal wall merges adjacent columns into one variable.
    x = tuple(3+2*j for j in range(n))
    tested = 0
    for pi in perms:
        for h in (1,2,7):
            flux = []
            for l in range(n-1):
                i,j = pi[l:l+2]
                y = [x[k] for k in pi[:l]]+[x[i]+x[j]]+[x[k] for k in pi[l+2:]]
                yp = y[:]
                yp[l] += h
                def integral(exps):
                    s,den = 0,1
                    for a in exps:
                        s += a
                        den = den*s % p
                    return pow(den,-1,p)
                flux.append(prod(x)*(integral(yp)-integral(y)) % p)
            for l,j in enumerate(pi):
                xp=list(x)
                xp[j] += h
                lhs=x[j]*(chamber_weight(pi,xp)-chamber_weight(pi,x)) % p
                rhs=((flux[l] if l<n-1 else 0)-(flux[l-1] if l else 0)) % p
                assert lhs==rhs, (n,pi,h,j,lhs,rhs)
                tested += 1
    print("local wall-flux identities verified",tested,flush=True)
```

```python
from itertools import combinations
from math import prod
from collections import Counter

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
priority = [(0,11,14,17,32,47),(11,14,17,32,47,52)]
low = [(0,1,4,10,11,14),(0,1,4,10,14,17),(0,1,4,10,17,52),
       (0,1,4,10,28,32),(0,4,11,14,28,32),(0,10,11,14,17,32),
       (1,4,10,11,14,28),(1,4,10,11,17,43),(1,4,10,14,17,28),
       (1,4,11,14,17,32),(4,10,11,14,28,32),(4,10,11,17,32,43),
       (4,10,14,28,32,52),(4,10,17,28,32,43),(4,10,17,32,43,52),
       (4,10,28,32,43,52),(4,17,28,32,43,52),(10,11,14,17,28,32),
       (14,17,28,32,47,52),(0,1,4,11,14,32),(0,1,4,14,17,28),
       (0,1,4,14,17,32),(0,1,4,17,43,52),(0,1,10,11,17,51),
       (0,1,10,11,28,32),(0,1,10,11,32,43),(0,1,10,14,17,28),
       (0,1,10,14,28,52),(0,1,11,14,17,28),(0,1,11,17,47,51)]

def affine_x(S,p):
    sq = {j*j%p for j in range(p)}
    return {x for x in range(p) if prod(x+s for s in S)%p in sq}

def unique_unit_solve(M,p):
    m = p*p
    k = len(M)
    for j in range(k):
        a = next((i for i in range(j,k) if M[i][j]%p),None)
        if a is None:
            return None
        M[j],M[a] = M[a],M[j]
        inv = pow(M[j][j],-1,m)
        M[j][j:] = [(x*inv)%m for x in M[j][j:]]
        for i in range(k):
            if i!=j and (v:=M[i][j]):
                M[i][j:] = [(x-v*y)%m for x,y in zip(M[i][j:],M[j][j:])]
    return [row[-1] for row in M]

def tangent(S,p,cap):
    # At P+ write t=1/x, y=t^-3 U, U(0)=1.
    m = p*p
    F = [1]
    for s in S:
        F = [(a+s*b)%m for a,b in zip(F+[0],[0]+F)]
    U = [1]
    for k in range(1,2*cap+3):
        U.append(((F[k] if k<len(F) else 0)
                   -sum(U[i]*U[k-i] for i in range(1,k)))*pow(2,-1,m)%m)
    for n in range(3,cap+1):
        # f=B(x)y-polynomial_part(B(x)y), B monic of degree n-3.
        # Impose ord_{P+} f >= n-2 over Z_p by a unit linear system.
        d = n-3
        M = [[U[k+j+3] for j in range(d)]+[-U[k+n]%m]
             for k in range(1,n-2)]
        b = unique_unit_solve(M,p)
        if b is None:
            continue
        b.append(1)
        def coef(k):
            return sum(c*U[k+j+3] for j,c in enumerate(b))%m
        c0,c1,h0,h1 = [coef(k) for k in range(n-2,n+2)]
        if c0%p or c1%p:
            continue
        assert h0%p
        # The two residual zeros near P+ have distinguished quadratic
        # t² + p*A*t + p*B0 modulo p² (Weierstrass preparation).
        B0 = (c0//p)*pow(h0,-1,p)%p
        A = ((c1//p)-B0*h1)*pow(h0,-1,p)%p
        # Div(f)=(n-2)P+ + Q1+Q2 - nP-. Integrate dx/y,x dx/y
        # from P+ to Q1,Q2, using sum t_i=-p*A, sum t_i²=-2p*B0.
        v0,v1 = B0,(A-sum(S)*pow(2,-1,p)*B0)%p
        root = v1*pow(v0,-1,p)%p if v0 else "infinity" if v1 else "undetermined"
        return dict(n=n,b=b,coeffs=(c0,c1,h0,h1),AB=(A,B0),
                    log_over_p=(v0,v1),differential_zero_x=root)
    return None

for S in priority:
    print("priority",S,"p=13",tangent(S,13,45))

hist = Counter()
cert = []
for S in combinations(H,6):
    for p in (7,11):
        branch = {-s%p for s in S}
        if len(branch)!=6 or affine_x(S,p)!=branch:
            continue
        T = tangent(S,p,36)
        z = T["differential_zero_x"] if T else "not reached"
        clean = isinstance(z,int) and z not in branch
        hist[p,clean] += 1
        if clean:
            cert.append((S,p,z))
        if S in low:
            print("previously certified rank<=1",S,"p",p,"clean",clean,T)
print("8-point reductions (p,clean)",sorted(hist.items()))
print("clean candidates, rank still to cross-check unless printed above",cert)
```

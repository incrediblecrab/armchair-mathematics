```python
from functools import cache
from math import comb

@cache
def G(q,d,j):
    if not 0 <= j <= d: return 0
    if not j: return 1
    return G(q,d,j-1)*(q**(d-j+1)-1)//(q**j-1)

def mu(q,j):
    return (-1)**j*q**comb(j,2)

def accumulate(p,w,f,g):
    for i,c in enumerate(f):
        for j,e in enumerate(g):
            p[i+j] += w*c*e

def reduced(coeff):
    # coeff contains all coefficients of chi^rev except its top coefficient.
    # The missing coefficient is -sum(coeff), by the Mobius recurrence.
    # Divide by x-1 after the rank sign twist.
    s = 0
    out = []
    for c in coeff:
        s -= c
        out.append((-1)**len(coeff)*s)
    return out

@cache
def trunc_H(q,d,k):
    if k==0: return (1,)
    p = [0]*k
    for i in range(k):
        coeff = [G(q,d-i,j)*mu(q,j) for j in range(k-i)]
        accumulate(p,G(q,d,i),trunc_H(q,i,i),reduced(coeff))
    return tuple(p)

def kernel_H(q,r,h,a,b):
    # Compute H* (-bar(kappa)) = delta, grouping its last convolution step
    # by the rank of the penultimate flat. Mobius values inside the modified
    # hyperplanes are computed in the appropriate truncated subspace lattice.
    n,D = r-1,2*h
    u = G(q,D,n)-a*G(q,h,n)-b*G(q,h-1,n)
    types = ((u,n),(a,h),(b,h-1))
    p = [0]*r
    for i in range(n):
        coeff = [G(q,D,s)*G(q,s,i)*mu(q,s-i) for s in range(i,n)]
        last = 0
        for count,d in types:
            mob = -sum(G(q,d-i,j)*mu(q,j) for j in range(n-i))
            last += count*G(q,d,i)*mob
        accumulate(p,1,trunc_H(q,i,i),reduced(coeff+[last]))
    for count,d in types:
        accumulate(p,count,trunc_H(q,d,n),(1,))
    return tuple(p)

@cache
def perm_basis(q,n):
    # P counts stable ascents by t with weight q^inv, refined by last value.
    # B is the same refinement with the final ascent forbidden.
    if n==1: return ((1,),),((1,),)
    old,blue = perm_basis(q,n-1)
    P,B = [],[]
    for k in range(1,n+1):
        w = q**(n-k)
        s = [0]*(1+n//2)
        for f in old[k-1:]:
            for j,c in enumerate(f): s[j] += w*c
        B.append(tuple(s))
        for f in blue[:k-1]:
            for j,c in enumerate(f):
                if c: s[j+1] += w*c
        P.append(tuple(s))
    return tuple(P),tuple(B)

def basis_H(q,r,h,a,b):
    n,D = r-1,2*h
    u = G(q,D,n)-a*G(q,h,n)-b*G(q,h-1,n)
    P,_ = perm_basis(q,n)
    weights = [u+a*G(q,h-k,n-k)+b*G(q,h-1-k,n-k)-G(q,D-k,n-k)
               for k in range(1,n+1)]
    assert min(weights)>=0
    g = tuple(sum(w*f[j] for w,f in zip(weights,P)) for j in range(n//2+1))
    H = [0]*r
    for j,c in enumerate(g):
        for i in range(n-2*j+1):
            H[i+j] += c*comb(n-2*j,i)
    return tuple(H),g

grid = [(q,r,h) for q in (2,3,5) for r in range(5,17) for h in (r+1,r+2,2*r)]
grid += [(4,24,25),(2,40,41),(7,32,64)]
count = 0
for q,r,h in grid:
    L = q**(h*(r-1))
    for a,b in ((0,0),(L,0),(0,L),(L//2,L-L//2),(L//3,L//5),(1,L-2)):
        H,g = basis_H(q,r,h,a,b)
        assert H == kernel_H(q,r,h,a,b), (q,r,h,a,b)
        count += 1
        if (q,r,h,a,b)==(2,5,6,2**23,2**23):
            A,B,C = g
            print("full mixed packing (q,r,h,a,b)",(q,r,h,a,b),
                  "gamma",g,"H*",H,"gamma discriminant",B*B-4*A*C)
print("Independent reduced-kernel inversion agrees with the nonnegative",
      "permutation-basis formula:",count,"instances across",len(grid),"triangles.")
```

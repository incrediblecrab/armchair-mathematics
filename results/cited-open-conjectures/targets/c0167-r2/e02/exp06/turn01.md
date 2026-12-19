```python
from math import isqrt
from collections import Counter
import sympy as sp

# Work with M=A+I, so its second eigenvalue is exactly the target lambda_2+1.
U = 1 << 64
def cells(t,a,b,c,sw):
    m = [t,t-b-c,b,c,a,a,a,a]  # L,R0,R1,R2,A1,A2,B1,B2
    group = [0,1,1,1,2,2,3,3]
    neighbors = [{4,5},{6,7},{4,6},{4,7}]
    def edge(i,j):
        if i > j: return edge(j,i)
        if i < 4 <= j: return (j in neighbors[i]) != sw
        return group[i] == group[j]
    keep = [i for i in range(8) if m[i]]
    C = [[int(edge(i,j)) for j in keep] for i in keep]
    m = [m[i] for i in keep]
    M = [[z*v for z,v in zip(row,m)] for row in C]
    d = [sum(row)-1 for row in M]
    terms = Counter()
    for i,v in enumerate(m):
        terms[d[i]**2] += v*(v-1)//2
        for j in range(i):
            if C[i][j]: terms[d[i]*d[j]] += v*m[j]
    lo = hi = 0
    for z,e in terms.items():
        w = (U*e)**2
        r = isqrt(w//z)
        lo += r
        hi += r + (r*r*z != w)
    return M,lo,hi

def above(M,p,q):
    # Leading principal minors of q*(xI-M), x=p/q, by Bareiss.
    # M is diagonally similar to symmetric, also on each leading submatrix.
    n = len(M)
    H = [[(p if i==j else 0)-q*z for j,z in enumerate(row)]
         for i,row in enumerate(M)]
    prev = 1
    changes = 0
    for i in range(n):
        v = H[i][i]
        if not v:
            # Descartes is exact for a real-rooted polynomial, ignoring zeros.
            coeff = sp.Matrix([[(q*z if i!=j else q*z-p)
                                for j,z in enumerate(row)]
                               for i,row in enumerate(M)]).charpoly().all_coeffs()
            signs = [z>0 for z in coeff if z]
            return sum(x!=y for x,y in zip(signs,signs[1:]))
        changes += (prev>0) != (v>0)
        for j in range(i+1,n):
            u = H[j][i]
            for k in range(i+1,n):
                H[j][k] = (v*H[j][k]-u*H[i][k])//prev
        prev = v
    return changes

cases = {(t,a,b,c) for t in range(3,19) for a in range(1,13)
         for b in range(1,t) for c in range(1,min(b,t-b)+1)}
for t in (32,128,1024,10**5,10**9):
    for a in {1,2,5,max(1,t//8),t,8*t,t*t}:
        for s in {2,3,t//4,t//2,t-1,t}:
            for c in {1,max(1,s//4),s//2}:
                cases.add((t,a,s-c,c))
counts = Counter()
ratio_fails = []
# Test the stronger spectral-loss estimate S >= as/(t+2a) as a diagnostic.
for t,a,b,c in sorted(cases):
    M,l0,h0 = cells(t,a,b,c,False)
    _,l1,h1 = cells(t,a,b,c,True)
    lo,hi = min(l0,l1),min(h0,h1)
    if hi < t*U or above(M,hi,U)>=2:
        print("EXACT VIOLATION", (t,a,b,c), "R* bounds",lo,hi,U,
              "mate bounds",(l0,h0),(l1,h1),"M",M,flush=True)
        break
    if above(M,lo,U)>=2:
        print("UNRESOLVED rounding",(t,a,b,c),flush=True)
        break
    counts["certified nonviolations"] += 1
    counts["switch strictly lowers index"] += h1 < l0
    k = t+2*a
    if above(M,k*k-a*(b+c),k)>=2:
        counts["spectral estimate fails"] += 1
        if len(ratio_fails)<4: ratio_fails.append((t,a,b,c))
    counts["D* >= as/k possible"] += (k*U-lo)*k >= U*a*(b+c)
else:
    print(dict(counts),"first spectral estimate failures",ratio_fails)

# Certified deficit and margin intervals at informative scales, both in units 1/U.
for t,a,b,c in [(4,1,1,1),(32,1,1,1),(1024,1,1,1),
                (1024,1,1023,1),(1024,1,512,512),(32,1024,31,1)]:
    M,l0,h0 = cells(t,a,b,c,False)
    _,l1,h1 = cells(t,a,b,c,True)
    lo,hi = min(l0,l1),min(h0,h1)
    k = t+2*a
    x,y = t*U,k*U
    while y-x>1:
        z=(x+y)//2
        if above(M,z,U)>=2: x=z
        else: y=z
    print((t,a,b,c),"D* numerator interval",(k*U-hi,k*U-lo),
          "margin numerator interval",(lo-y,hi-x),"denominator",U)
```

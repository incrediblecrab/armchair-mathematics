```python
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import isqrt, comb

# Hub degrees a >= b >= c.  A(L(F))+I is diag(J_a,J_b,J_c)
# plus a matrix of maximum absolute row sum 2, so theta <= b+2.
# The three internal cliques alone give R > (a+b+c)/2-3.
# Thus only (a-b)+c <= 9 requires a search.
Q = 1 << 28
stats = Counter()
unresolved = []
smallest = []
boxes = 0

@lru_cache(None)
def weight(i,j):
    return isqrt(Q*Q//(i*j))

def inertia(a,b,c,h,u,v,z,p,q):
    # Number of incidence-Gram eigenvalues > p/q, for p/q > 3.
    x,y,w = p-q,p-2*q,p-3*q
    assert w > 0
    base = x*y*w
    L,M,N = q*q*y*w, q*q*x*w, q*q*x*y
    A = (a*q-p)*base + (a-h-u-z)*L + (h+u)*M + z*N
    B = (b*q-p)*base + (b-h-v-z)*L + (h+v)*M + z*N
    C = (c*q-p)*base + (c-u-v-z)*L + (u+v)*M + z*N
    H,U,V = h*M+z*N,u*M+z*N,v*M+z*N
    coeff = (1,-A-B-C,A*B+A*C+B*C-H*H-U*U-V*V,
             -A*B*C-2*H*U*V+A*V*V+B*U*U+C*H*H)
    signs = [k>0 for k in coeff if k]
    return sum(i != j for i,j in zip(signs,signs[1:]))

def hubsum(k,counts):
    return sum(comb(n,2)*weight(k+i-1,k+i-1)
               for i,n in enumerate(counts) if n>=2) + sum(
        counts[i]*counts[j]*weight(k+i-1,k+j-1)
        for i,j in ((0,1),(0,2),(1,2)) if counts[i] and counts[j])

def box_bound(a,b,c):
    if b<2:
        return False
    # Charge half of each big vertex to its incident edges. Subtract
    # the squared-weight differences on big-big edges. Small-big edges
    # pay at least their charge since D_small <= c+1 <= 2 D_big.
    E = sum(F(k*k,8*(k-1)**3) for k in (a,b)) + F((a-b)**2,8*b*b)
    Rlo = F(a+b,2)-E+F(c*(c-1),2*(c+1))
    # Connectivity requires at least one small-big edge.
    Rlo += max(0,F(weight(a+1,c+1),Q)-F(1,2*b))
    up = F(b+2)
    if b>c+1:
        # Project away the a-clique constant. The a,c block has
        # top eigenvalue <= c+1; coupling to b has norm <= sqrt(2).
        up = min(up,b+F(2,b-c-1))
    return Rlo >= up

for c in range(1,10):
    for d in range(10-c):
        for b in range(c,32):
            a = b+d
            n = a+b+c
            if n<6:
                continue
            boxes += 1
            if box_bound(a,b,c):
                stats['degree boxes certified collectively'] += 1
                continue
            stats['degree boxes enumerated'] += 1
            for z in range(c+1):
                for u in range(c-z+1):
                    for v in range(c-z-u+1):
                        for h in range(min(a-u-z,b-v-z)+1):
                            if not z and sum(i>0 for i in (h,u,v))<2:
                                continue
                            counts = ((a-h-u-z,h+u,z),(b-h-v-z,h+v,z),
                                      (c-u-v-z,u+v,z))
                            m = sum(comb(k,2) for k in (a,b,c))+h+u+v+3*z
                            deg = [k+i-1 for k,s in zip((a,b,c),counts)
                                   for i,j in enumerate(s) if j]
                            if 2*min(deg)>=n-2:
                                stats['minimum degree filter'] += 1
                                continue
                            args = a,b,c,h,u,v,z
                            D = max(deg)
                            if m>2*D and inertia(*args,m+D,D)<=1:
                                stats['m >= Delta theta'] += 1
                                continue
                            r = sum(hubsum(k,s) for k,s in zip((a,b,c),counts))
                            for k,l,j in ((a,b,h),(a,c,u),(b,c,v)):
                                if j:
                                    r += j*weight(k,l)
                                if z:
                                    r += z*weight(k+1,l+1)
                            if r*r >= (comb(n,2)-m)*Q*Q:
                                stats['complement filter'] += 1
                                continue
                            if inertia(*args,r+Q,Q)<=1:
                                stats['direct Randic and inertia'] += 1
                                # Record an exact certified gap lower bound to 1/1024.
                                lo,hi = 0,(r-2*Q)*1024//Q
                                while hi-lo>1:
                                    mid=(hi+lo)//2
                                    if inertia(*args,r+Q-mid*(Q//1024),Q)<=1:
                                        lo=mid
                                    else:
                                        hi=mid
                                smallest.append((lo,args))
                            else:
                                unresolved.append((args,r,Q))
print("Degree boxes:",boxes,dict(stats))
print("Unresolved:",len(unresolved),unresolved[:12])
print("Smallest direct-certificate gap bounds (units 1/1024; a,b,c,c12,c13,c23,c123):",
      sorted(smallest)[:6])
```

```python
from math import factorial, comb

# Extend the three adjacent inequalities to infinite strips using the
# fixed-column log-convexity certificates for k<=19 in the research log.
K, N = 19, 1700

def det_int(a):
    sign, old = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            t = next((i for i in range(j+1,len(a)) if a[i][j]), None)
            if t is None:
                return 0
            a[j],a[t] = a[t],a[j]
            sign = -sign
        p = a[j][j]
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                a[i][h] = (p*a[i][h]-a[i][j]*a[j][h])//old
        old = p
    return sign*a[-1][-1]

# Write I_d(2x)=I_0(2x)*e_d(y,z), y=1/x, z=I_1(2x)/I_0(2x).
# Evaluate all leading Toeplitz determinants exactly at an integer grid.
def toeplitz(y,z):
    e = [1,z]
    for d in range(1,K-1):
        e.append(e[d-1]-d*y*e[d])
    prev,cur = [1]*K,e
    out = [1,1]
    for r in range(1,K):
        nxt = []
        for d in range(K-r):
            if prev[d]:
                v = (cur[d]**2-cur[abs(d-1)]*cur[d+1])//prev[d]
            else:
                v = det_int([[e[abs(d+i-j)] for j in range(r+1)]
                             for i in range(r+1)])
            nxt.append(v)
        out.append(nxt[0])
        prev,cur = cur,nxt
    return out

def interpolate(vals,start):
    a = list(vals)
    coeff = []
    while a:
        q,r = divmod(a[0],factorial(len(coeff)))
        assert r == 0
        coeff.append(q)
        a = [v-u for u,v in zip(a,a[1:])]
    p = [coeff[-1]]
    for j in range(len(coeff)-2,-1,-1):
        b = start+j
        p = [coeff[j]-b*p[0]]+[p[i-1]-b*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

# The y-degree is <= max_sigma sum_i |i-sigma(i)| = floor(k^2/2).
grid = [[] for _ in range(K+1)]
for y in range(1,K*K//2+2):
    vals = [toeplitz(y,z) for z in range(2,K+3)]
    for k in range(1,K+1):
        if y <= k*k//2+1:
            grid[k].append(interpolate([vals[z][k] for z in range(k+1)],2))

A = [[1]+[0]*N]
prevF = A[0]
spot = toeplitz(-3,23)
for k in range(1,K+1):
    by_l = [interpolate([u[l] for u in grid[k]],1) for l in range(k+1)]
    assert sum(c*(-3)**p*23**l for l,u in enumerate(by_l)
               for p,c in enumerate(u)) == spot[k]
    pmax = max(p for u in by_l for p,c in enumerate(u) if c)
    terms = [[(l,u[p]) for l,u in enumerate(by_l) if u[p]] for p in range(pmax+1)]

    # h[r][l]=r![x^r] I_0(2x)^(k-l) I_1(2x)^l.
    h = [[1]+[0]*k]
    for r in range(1,2*N+pmax+1):
        v = h[-1]
        h.append([(2*r*((k-l)*(v[l+1] if l<k else 0)+l*v[l-1]))//(r+l)
                  if r%2==l%2 else 0 for l in range(k+1)])
    F = []
    central = 1
    for s in range(N+1):
        num,den = 0,central
        for p,items in enumerate(terms):
            if p:
                num *= 2*s+p
                den *= 2*s+p
            num += sum(c*h[2*s+p][l] for l,c in items)
        q,r = divmod(num,den)
        assert r == 0
        F.append(q)
        central = central*(4*s+2)//(s+1)
    del h
    A.append([x-y for x,y in zip(F,prevF)])
    assert all(F[s] == factorial(s) for s in range(k+1))
    assert all(x>0 for x in A[k][k:])
    prevF = F

assert A[9][17] == 4142847526101
assert all(A[2][s] == comb(2*s,s)//(s+1)-1 for s in range(1,N+1))
def B(s,k):
    return A[k][s+1]-A[k-1][s]

# R_k(s)=A(s+1,k)/A(s,k) is nondecreasing past 2k+2 by the
# log's fixed-column theorem, and <= k^2 there since A(s,k)<=k^(2s)
# (encode each transposed RSK tableau by its sequence of row indices).
# One anchor L(t,k)>(k-1)^2 gives R_k(s)>R_{k-1}(s) for all s>=t.
# Hence A(s,k-1)/A(s,k) decreases and L(s,k) increases there.
# It remains > (k-1)^2 >= L(s,k-1), proving all three tail tests.
anchors = []
counts = [[0,0,0] for _ in range(3)]  # positive, zero, negative
first_failure = [None]*3
for k in range(2,K+1):
    t = next((s for s in range(2*k+2,N)
              if B(s,k) > (k-1)**2*A[k][s]),None)
    anchors.append(t)
    for s in range(k,t if t is not None else N-1):
        z = (A[k-1][s]*A[k][s+1]-A[k][s]*A[k-1][s+1],
             B(s,k)*A[k-1][s]-B(s,k-1)*A[k][s],
             B(s+1,k)*A[k][s]-B(s,k)*A[k][s+1])
        for i,v in enumerate(z):
            counts[i][0 if v>0 else 1 if v==0 else 2] += 1
            if v<0 and first_failure[i] is None:
                first_failure[i] = (s,k,v)
print("Infinite-strip anchors, k=2..19:", anchors)
print("Finite remainders (+,0,-): TP2, column rate, size rate:",counts)
print("First failures:",first_failure)
print("Boundary rates L(k,k):", [B(k,k) for k in range(1,K+1)])
```

```python
from math import comb, prod
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R, u, s0, s1, s2, s3 = ring("u,s0,s1,s2,s3", ZZ)
one, zero = R.one, R.zero

def gaussians(r, q):
    G = [[zero] * (r + 1) for _ in range(r + 1)]
    for n in range(r + 1):
        G[n][0] = one
        for j in range(1, n + 1):
            G[n][j] = G[n-1][j-1] + q**j * G[n-1][j]
    return G

def gamma(r, G, bottom):
    # Z_ij sums zeta over rank-j endpoints above a fixed rank-i flat.
    Z = [bottom] + [
        [G[r-i][j-i] if j >= i else zero for j in range(r+1)]
        for i in range(1, r+1)]
    U = [[zero] * (r+1) for _ in Z]
    for i in range(r+1):
        U[i][i] = one
        for j in range(i+1, r+1):
            U[i][j] = -sum(U[i][k]*Z[k][j] for k in range(i,j))

    # H is the last column of -bar(K)^(-1).
    # K_ij = (-1)^(j-i) sum_k U_ik Z_kj x^(k-i).
    H = [None]*r + [[one]]
    for i in reversed(range(r)):
        h = [zero]*(r-i)
        for j in range(i+1,r+1):
            prefix = zero
            for k in range(i,j):
                prefix = prefix + U[i][k]*Z[k][j]
                b = (-1)**(j-i+1)*prefix  # coefficient after division by x-1
                for l,v in enumerate(H[j]):
                    h[k-i+l] = h[k-i+l] + b*v
            assert prefix + U[i][j] == 0
        assert h == h[::-1]
        H[i] = h

    h = H[0][:]
    g = []
    for k in range((r-1)//2+1):
        v = h[k]
        g.append(v)
        for j in range(r-2*k):
            h[j+k] = h[j+k] - comb(r-1-2*k,j)*v
    assert not any(h)
    return g

def single(r,q,G,m):
    return gamma(r,G,[one]+[
        G[r][j]-G[r-2][j]-(q+1-m)*(G[r-1][j]-G[r-2][j])
        for j in range(1,r+1)])

def triple(q,G,ms):
    w = [one]
    for m in ms:
        z = [zero]*(len(w)+2)
        for i,c in enumerate(w):
            z[i] = z[i]+c
            z[i+1] = z[i+1]-m*c
            z[i+2] = z[i+2]+(m-1)*c
        w = z
    return gamma(6,G,[one]+[
        sum(w[k]*G[6-k][j] for k in range(7)) for j in range(1,7)])

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def ev(f,pt):
    return sum(int(c)*prod(v**i for v,i in zip(pt,e)) for e,c in f.items())

def stats(f,n,degree):
    neg = [(e,int(c)) for e,c in f.items() if c<0]
    pure = []
    for j in range(n):
        exp = [0]*5
        exp[1+j] = degree
        pure.append(int(f.get(tuple(exp),0)))
    assert all(sum(e[1:])==degree for e in f)
    return dict(u_degree=max(e[0] for e in f), terms=len(f), negative=len(neg),
                minimum_coefficient=int(min(f.values())), pure_at_u0=pure,
                first_negative=min(neg) if neg else None)

def print_case(label,g):
    print(label,"gamma",g,"discriminant",disc(g),flush=True)

for r in (6,7):
    q = u+2
    G = gaussians(r,q)
    lo,hi = single(r,q,G,2),single(r,q,G,q+1)
    g = [s0*a+s1*b for a,b in zip(lo,hi)]
    D = disc(g)
    print("SINGLE",r,"homogeneous gamma coefficient checks",
          [(sum(c<0 for c in f.values()),stats(f,2,1)["pure_at_u0"]) for f in g])
    print("SINGLE",r,"discriminant",stats(D,2,2 if r==6 else 4),flush=True)
    for m in (2,3):
        print_case(("single",r,2,m),[ev(f,(0,3-m,m-2,0,0)) for f in g])

q = u+8
G = gaussians(6,q)
corners = [triple(q,G,[3]*j+[2]*(3-j)) for j in range(4)]
# Symmetric multiaffinity: finite differences at (2,2,2) multiply
# elementary symmetric functions of (m1-2,m2-2,m3-2).
B = [[sum((-1)**(k-j)*comb(k,j)*corners[j][l] for j in range(k+1))
      for l in range(3)] for k in range(4)]
L = s0+s1+s2+s3
E = [one,s1+s2+s3,s1*s2+s1*s3+s2*s3,s1*s2*s3]
# m_i = 2 + u*s_i/L, with s0 the unused allowance. Covers the whole simplex.
g = [sum(B[k][l]*u**k*E[k]*L**(3-k) for k in range(4)) for l in range(3)]
D = disc(g)
print("TRIPLE homogeneous gamma coefficient checks",
      [(sum(c<0 for c in f.values()),stats(f,4,3)["pure_at_u0"]) for f in g])
print("TRIPLE discriminant",stats(D,4,6),flush=True)
thin = [sum(B[k][l]*([one,u,zero,zero][k]) for k in range(4)) for l in range(3)]
dt = disc(thin)
print("THIN discriminant in q-8: degree, min coefficient, negative terms, constant",
      max(e[0] for e in dt),int(min(dt.values())),sum(c<0 for c in dt.values()),
      ev(dt,(0,0,0,0,0)))
for p in (11,13,101):
    print_case(("thin",p,(p-6,2,2)),[ev(f,(p-8,0,0,0,0)) for f in thin])

count = 0
for p in primerange(11,150):
    C = [[ev(f,(p-8,0,0,0,0)) for f in row] for row in B]
    for a in range((p-8)//3+1):
        for b in range(a,(p-8-a)//2+1):
            for c in range(b,p-8-a-b+1):
                e = (1,a+b+c,a*b+a*c+b*c,a*b*c)
                v = [sum(e[k]*C[k][l] for k in range(4)) for l in range(3)]
                count += 1
                if min(v)<=0 or disc(v)<=0:
                    print_case(("inspect triple",p,(a+2,b+2,c+2)),v)
                    raise SystemExit
print("TRIPLE finite sweep: strictly positive gamma and discriminant in",count,
      "unordered cases, primes 11..149")
```

```python
from math import comb

def from_definitions(a, b, m, n):
    types = sorted((i+j+w, w, i, j)
                   for w in (0, 1)
                   for i in range(min(a, 6)+1)
                   for j in range(min(b, 6-i)+1)
                   if i+j+w <= 6 and (not w or i+j > 0))
    types.append((7, 2, 0, 0))
    N = len(types)
    rank = [t[0] for t in types]

    # Compress an invariant incidence function by summing over all upper
    # flats of each type above one fixed lower flat. Convolution becomes
    # ordinary matrix multiplication, with no further multiplicity factor.
    Z = [[0]*N for _ in types]
    for h, (_, w, i, j) in enumerate(types):
        Z[h][h] = 1
        Z[h][-1] = 1
        for k in range(h+1, N-1):
            _, v, s, t = types[k]
            if v >= w and s >= i and t >= j:
                Z[h][k] = comb(a-i, s-i)*comb(b-j, t-j)
                if v == 0:
                    Z[h][k] *= m**(s-i)*n**(t-j)

    U = [[0]*N for _ in types]
    for h in range(N):
        U[h][h] = 1
        for k in range(h+1, N):
            if Z[h][k]:
                U[h][k] = -sum(U[h][u]*Z[u][k] for u in range(h, k))

    # chi^rev = mu^rev * zeta. Compute the top column of -bar(K)^(-1)
    # for K = (chi^rev)^sgn, dividing by x-1 using partial sums.
    H = [None]*N
    H[-1] = [1]
    for h in reversed(range(N-1)):
        H[h] = [0]*(7-rank[h])
        for k in range(h+1, N):
            if not Z[h][k]:
                continue
            d = rank[k]-rank[h]
            K = [0]*(d+1)
            for u in range(h, k+1):
                K[rank[u]-rank[h]] += (-1)**d * U[h][u]*Z[u][k]
            assert sum(K) == 0
            c = 0
            for i in range(d):
                c -= K[i]
                for j, v in enumerate(H[k]):
                    H[h][i+j] += c*v

    h = H[0]
    g = []
    for i in range(4):
        g.append(h[i]-sum(c*comb(6-2*j, i-j) for j,c in enumerate(g)))
    assert all(v == sum(c*comb(6-2*j, i-j) for j,c in enumerate(g)
                        if j <= i <= 6-j) for i,v in enumerate(h))
    return tuple(g), tuple(h)

# With k size-three legs and L-k size-two legs, e_p(z-2) = C(k,p).
# Double forward differences thus extract precisely the previous B[p,j],
# now directly from Definitions 2.4, 2.8 and 3.1, without using flag h.
V = {(L,k): from_definitions(L-k,k,2,3)[0]
     for L in range(7,14) for k in range(7)}
B = {}
for p in range(7):
    for j in range(7):
        g = tuple(sum((-1)**(p-k+j-u)*comb(p,k)*comb(j,u)*V[7+u,k][s]
                      for k in range(p+1) for u in range(j+1))
                  for s in range(4))
        if p+j <= 6:
            B[p,j] = g
        else:
            assert g == (0,0,0,0)

def signs(g):
    d,c,b,a = g
    return (a, d-c+b-a, a-5*b+25*c-125*d, d)

print("p | componentwise minima over j of: [t^3]B, B(-1), -125 B(-1/5), B(0)")
for p in range(7):
    bounds = tuple(map(min, zip(*(signs(B[p,j]) for j in range(7-p)))))
    assert min(bounds) > 0
    print(p, bounds)

for a,b,m,n in [(6,1,2,3), (4,3,2,100), (7,4,5,1000), (19,13,7,23)]:
    g,h = from_definitions(a,b,m,n)
    e = [sum(comb(a,i)*comb(b,p-i)*(m-2)**i*(n-2)**(p-i)
             for i in range(max(0,p-b),min(a,p)+1)) for p in range(7)]
    assert g == tuple(sum(e[p]*comb(a+b-7,j)*row[s] for (p,j),row in B.items())
                      for s in range(4))
    print("verified parameters", (a,b,m,n), "gamma", g)
    if (a,b,m,n) == (6,1,2,3):
        print("dual Chow coefficients, low to high:", h)
```

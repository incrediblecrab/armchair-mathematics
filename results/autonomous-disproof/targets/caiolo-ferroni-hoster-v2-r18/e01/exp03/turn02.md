```python
from itertools import combinations
from math import comb

def gaussian(r, q):
    G = [[0]*(r+1) for _ in range(r+1)]
    for n in range(r+1):
        G[n][0] = 1
        for j in range(1, n+1):
            G[n][j] = G[n-1][j-1] + q**j*G[n-1][j]
    return G

def gamma(r, G, row):
    Z = [row] + [[G[r-i][j-i] if j >= i else 0 for j in range(r+1)]
                 for i in range(1,r+1)]
    U = [[0]*(r+1) for _ in Z]
    for i in range(r+1):
        U[i][i] = 1
        for j in range(i+1,r+1):
            U[i][j] = -sum(U[i][k]*Z[k][j] for k in range(i,j))
    H = [None]*r + [[1]]
    for i in reversed(range(r)):
        h = [0]*(r-i)
        for j in range(i+1,r+1):
            prefix = 0
            for k in range(i,j):
                prefix += U[i][k]*Z[k][j]
                b = (-1)**(j-i+1)*prefix
                for l,v in enumerate(H[j]):
                    h[k-i+l] += b*v
            assert prefix + U[i][j] == 0
        assert h == h[::-1]
        H[i] = h
    h = H[0][:]
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k])
        for j in range(r-2*k):
            h[j+k] -= comb(r-1-2*k,j)*g[-1]
    assert not any(h)
    return g

def single(r,q,G,m):
    return gamma(r,G,[1]+[G[r][j]-G[r-2][j]-(q+1-m)*(G[r-1][j]-G[r-2][j])
                          for j in range(1,r+1)])

def triple(q,G,ms):
    w = [1]
    for m in ms:
        z = [0]*(len(w)+2)
        for k,v in enumerate(w):
            z[k] += v
            z[k+1] -= m*v
            z[k+2] += (m-1)*v
        w = z
    return gamma(6,G,[1]+[sum(v*G[6-k][j] for k,v in enumerate(w))
                          for j in range(1,7)])

# Encode multivariate monomials by base-8 exponents; no exponent reaches 8.
def mul(*fs):
    p = {0:1}
    for f in fs:
        z = {}
        for i,v in p.items():
            for j,w in f.items():
                z[i+j] = z.get(i+j,0)+v*w
        p = z
    return p

def lin(*terms):
    z = {}
    for c,f in terms:
        for i,v in f.items():
            z[i] = z.get(i,0)+c*v
    return z

def discriminant(g):
    a,b,c = g[:3]
    if len(g)==3:
        return lin((1,mul(b,b)),(-4,mul(a,c)))
    d = g[3]
    return lin((1,mul(b,b,c,c)),(-4,mul(a,c,c,c)),(-4,mul(b,b,b,d)),
               (-27,mul(a,a,d,d)),(18,mul(a,b,c,d)))

def certificate(label, rows):
    # For every barycentric monomial, check the coefficients in the
    # binomial(u,k) basis. This certifies all integer u>=0, not just samples.
    keys = sorted(set().union(*(row.keys() for row in rows)))
    bad,positive,zeros = [],0,0
    base = min(rows[0].get(i,0) for i in keys)
    for i in keys:
        a = [row.get(i,0) for row in rows]
        for k in range(len(rows)):
            v = a[0]
            if v<0:
                bad.append((i,k,v))
            positive += v>0
            zeros += v==0
            a = [y-x for x,y in zip(a,a[1:])]
    print(label, "monomials",len(keys),"min at u=0",base,
          "Newton signs (+,0,-)",(positive,zeros,len(bad)),
          "first negative",next(iter(bad),None),flush=True)

for r in (6,7):
    n = (r-1)//2+1
    ds = 2 if r==6 else 4
    bound = r*(r-1)//2
    rows = [[] for _ in range(n+1)]
    for u in range(ds*bound+1):
        q = u+2
        G = gaussian(r,q)
        lo,hi = single(r,q,G,2),single(r,q,G,q+1)
        if u==0:
            print("single (r,q)=", (r,q),"endpoint gammas",lo,hi,flush=True)
        g = [{1:a,8:b} for a,b in zip(lo,hi)]
        for col,f in zip(rows,g+[discriminant(g)]):
            col.append(f)
    for k in range(n):
        certificate(("single",r,"gamma",k),rows[k][:bound+1])
    certificate(("single",r,"D"),rows[-1])

X = [{8**j:1} for j in range(4)]
L = lin(*[(1,x) for x in X])
basis = [lin(*[(1,mul(*[X[j] for j in I],*([L]*(3-k))))
               for I in combinations((1,2,3),k)]) for k in range(4)]
rows = [[] for _ in range(4)]
thinrows = []
for u in range(31):
    q = u+8
    G = gaussian(6,q)
    C = [triple(q,G,[3]*j+[2]*(3-j)) for j in range(4)]
    B = [[sum((-1)**(k-j)*comb(k,j)*C[j][l] for j in range(k+1))
          for l in range(3)] for k in range(4)]
    g = [lin(*[(u**k*B[k][l],basis[k]) for k in range(4)]) for l in range(3)]
    for col,f in zip(rows,g+[discriminant(g)]):
        col.append(f)
    a,b,c = triple(q,G,[q-6,2,2])
    assert [a,b,c] == [B[0][l]+u*B[1][l] for l in range(3)]
    thinrows.append({0:b*b-4*a*c})
    if q in (11,13):
        print("thin",q,"gamma",(a,b,c),"D",thinrows[-1][0],flush=True)

for k in range(3):
    certificate(("triple","gamma",k),rows[k][:16])
certificate(("triple","D"),rows[-1])
certificate(("thin","D"),thinrows)
```

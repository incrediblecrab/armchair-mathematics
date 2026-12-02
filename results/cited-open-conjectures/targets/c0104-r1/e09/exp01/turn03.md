```python
from functools import cache
from math import comb, factorial, prod

def det(M):
    A = [row[:] for row in M]
    sign = prev = 1
    for i in range(len(A)-1):
        j = next((j for j in range(i,len(A)) if A[j][i]), None)
        if j is None:
            return 0
        if j != i:
            A[i], A[j] = A[j], A[i]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                v = A[j][k]*pivot - A[j][i]*A[i][k]
                assert v % prev == 0
                A[j][k] = v // prev
        prev = pivot
    return sign*A[-1][-1]

@cache
def falling(k):
    if not k:
        return (1,)
    p = falling(k-1)
    return tuple(x-(k-1)*y for x,y in zip((0,)+p,p+(0,)))

def newton(values):
    k = 0
    while values:
        q, rem = divmod(values[0], factorial(k))
        assert not rem
        yield k, q
        values = [y-x for x,y in zip(values, values[1:])]
        k += 1

# Independent extraction from (8.1). Only homogeneity and deg_x D <= S
# are used here; neither centering nor the upper bound S-R is needed.
def direct(K):
    r = len(K)
    R = comb(r,2)
    S = R+sum(K)
    u = S-R-2
    vals = []
    for a in range(R+3):
        factors = [tuple(h*a+n-h for h in range(1,n))
                   for n in range(K[-1]+r)]
        samples = []
        for x in range(S+1):
            P = [1]+[x*prod(x+v for v in f) for f in factors[1:]]
            samples.append(det([[P[i+j] for j in K] for i in range(r)]))
        vals.append(sum(q*falling(k)[u] for k,q in newton(samples) if k>=u))
    result = [0]*(R+3)
    for k,q in newton(vals):
        for j,f in enumerate(falling(k)):
            result[j] += q*f
    return result

# Predicted full layer from the 12 Hermite cores, after collecting
# shifted characters. Work with 288 times each normalized core.
def predicted(K):
    r = len(K)
    D = comb(r,2)+2
    W = prod(y-x for i,x in enumerate(K) for y in K[i+1:])
    lam = [x-i for i,x in reversed(list(enumerate(K)))]
    cs = [j-i for i,l in enumerate(lam) for j in range(l)]
    n,B,T = len(cs),sum(cs),sum(v*v for v in cs)
    N = comb(n,2)
    m = r*(r-1)*(r-2)*(r-3)
    f = [4*m*(r-1)*(r+1), 8*m*(2*r*r+1), 4*m*(3*r*r-8),
         -4*m*(2*r*r-11), m*(r*r-25)]
    g = [48*r*(r-2)*(r-1)**2, 24*(r-2)*(r-1)*(5*r*r-5*r+6),
         24*(r-2)*(r-1)*(r*r-r-5), -12*(r-3)*(r-2)*(r-1)*(r+2), 0]
    j = [24*r*(r-1)*(r+4), 48*(r-1)*(r*r+r+2),
         -12*(r-3)*(r-2)*(r-1), 0, 0]
    k = [-24*(r-6)*(r-2)*(r-1), -48*(r-2)*(r*r-4*r+5),
         12*(r-2)*(r*r+2*r+3), 0, 0]
    v = [f[i]+n*g[i]+(N+B)*j[i]+(N-B)*k[i] for i in range(5)]
    U = (r-1)*(n-2)*B+T-N
    v[0] += 288*U+144*(B*B-3*T+2*N)
    v[1] += 144*U
    assert all(not c for i,c in enumerate(v) if 2*i>D)
    out = []
    for p in range(D+1):
        z = W*sum(c*comb(D-2*i,p-i) for i,c in enumerate(v) if i<=p<=D-i)
        q,rem = divmod(z,288)
        assert not rem
        out.append(q)
    return out

cases = [(8,), (2,7), (0,1,2), (1,4,8), (0,1,3,6), (0,1,2,3,4),
         (0,2,5,6,9,13), (2,3,7,10,11,15,20,24)]
for K in cases:
    c = direct(K)
    assert c == predicted(K) and c == c[::-1]
    print("K =",K,"x power =",sum(K)-2,"coefficients =",len(c),
          "endpoint =",c[0],"middle =",c[(len(c)-1)//2], flush=True)
    if K == (0,1,3,6):
        normal = lambda n: 0 if n%2 else prod(range(1,n,2))
        print("rank-four (3,1) core at (a,b)=(1,0):",
              det([[normal(i+j) for j in K] for i in range(4)]),
              "versus full ordinary layer:",c, flush=True)
```

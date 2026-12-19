```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random

# Check the algebraic step linking the ordered-pair Pfaffian derivative
# to the beta integral, independently of the triangular cofactor solve.
@cache
def beta(i, j):
    return Fraction(1, i*comb(i+j-1, i))

@cache
def diffweights(d):
    D = lcm(*range(1, d+1))
    w = [0]*d
    u = 0
    for j in range(d, 0, -1):
        u += (-1)**(j-1)*comb(d, j)*(D//j)
        w[j-1] = u
    return D, tuple(w)

def pair_check(W, e, p, i, b):
    # f_1(z) sum_{w<z} f_i(w) - f_i(z) sum_{w<z} f_1(w)
    r = e-p-1
    D, w = diffweights(W+b)
    raw = 0
    for z, c in enumerate(w, r):
        A, B = z+W-e, z+b-1-e+i
        raw += c*(comb(A, W-1)*comb(B, b) - comb(B, b-1)*comb(A, W))

    # Kernel: [y^b](1-y)^(p+1-i) (1-(1-s)y)/(1-s*y).
    a = p+1-i
    def coeff(j):
        if j < 0:
            return 0
        return (-1)**j*comb(a,j) if a >= 0 else comb(j-a-1,j)
    val = sum(((1 if k==0 else 2)*coeff(b-k)-coeff(b-k-1))
              * beta(p+k+1, W-p) for k in range(b+1))
    assert Fraction(raw, D) == (-1)**p*val, (W,e,p,i,b)

rng = Random(71006)
for _ in range(512):
    W = rng.randint(4,64)
    e = rng.randint(2,W)
    p = rng.randint(0,e-2)
    i = rng.randint(2,e)
    b = rng.randint(e-i+1,W-i+1)
    pair_check(W,e,p,i,b)
print("512 ordered-pair path derivatives independently equal signed beta integrals.",
      flush=True)

@cache
def pascal(n):
    return tuple(comb(n,k) for k in range(n+1))

def cone(T,M):
    # T=(lambda_2,...,lambda_e); neither certificate depends on lambda_1.
    n, p, e = T[0], len(M), len(T)+1
    g = [0]*(n+1)
    cuts = []
    for i in range(e,1,-1):
        b = T[i-2]
        a = M[i-2] if i<=p+1 else 1
        new = [0]*(n+1)
        v = int(i>=p+2)
        for x in range(a,b+1):
            new[x] = v
            v += g[x]
        g = new
        if i==p+2:
            seed = g[1:b+1]
        if i<=p+1:
            cuts.append((b,g[b]))

    # Degree-(n-1) basis s^(n-1-k)(1-s)^k, with no binomial prefactor.
    # plus represents A-B; minus represents sum_{j<b}(2s)^j - (A-B).
    plus, minus = [0]*n, [0]*n
    for x,gx in enumerate(seed,1):
        room = (1 << (x-1))-gx
        assert room>=0
        for k,c in enumerate(pascal(n-x)):
            plus[k] += gx*c
            minus[k] += room*c
    for d,(b,h) in enumerate(cuts):
        for k,c in enumerate(pascal(n-b),d):
            plus[k] -= h*c
            minus[k] += h*c
    assert min(plus)>=0 and min(minus)>=0, (T,M,plus,minus)
    return plus, minus

def inners(T,p,M=()):
    j = len(M)
    if j==p:
        yield M
        return
    hi = min(T[j],M[-1]-1) if M else T[0]
    for b in range(p-j,hi+1):
        yield from inners(T,p,M+(b,))

for n in range(4,10):
    total = jagged = 0
    for k in range(1,n):
        for tail in combinations(range(n-1,0,-1),k):
            T = (n,)+tail
            for p in range(len(T)):
                for M in inners(T,p):
                    cone(T,M)
                    total += 1
                    jagged += any(a-b>1 for a,b in zip(M,M[1:]))
    print("lambda_2",n,"exhaustive tail/inner pairs",total,
          "jagged inners",jagged,"both polynomial certificates nonnegative",
          flush=True)

for n in (16,32,64,96):
    checked = set()
    for _ in range(500):
        e = rng.randint(4,min(n+1,40))
        T = (n,)+tuple(sorted(rng.sample(range(1,n),e-2),reverse=True))
        p = rng.randint(2,e-2)
        M = []
        for j in range(p):
            hi = min(T[j],M[-1]-1) if M else T[j]
            M.append(rng.randint(p-j,hi))
        M = tuple(M)
        if any(a-b>1 for a,b in zip(M,M[1:])) and (T,M) not in checked:
            cone(T,M)
            checked.add((T,M))
    print("lambda_2",n,"distinct jagged-inner families",len(checked),
          "both certificates nonnegative for every lambda_1 > lambda_2",flush=True)
```

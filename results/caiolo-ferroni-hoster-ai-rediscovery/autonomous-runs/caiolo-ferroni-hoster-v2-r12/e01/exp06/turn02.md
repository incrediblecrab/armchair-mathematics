```python
from functools import cache
from itertools import product
from math import comb

@cache
def G(n, k, q):
    if k == 0 or k == n:
        return 1
    return G(n-1, k-1, q) + q**k * G(n-1, k, q)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def experiment(h,a,b,r):
    top = (h,a,b)
    types = sorted((t for t in product(range(h+1),range(a+1),range(b+1))
                    if sum(t) < r), key=sum) + [top]
    edges = []
    for z,(e,i,j) in enumerate(types):
        edges.append([(p,e,f,i,k,j,l) for p,(f,k,l) in enumerate(types[:z])
                      if f <= e and k <= i and l <= j])
    ranks = [sum(t) for t in types[:-1]] + [r]
    full = (1 << (r-1))-1
    stable = [m for m in range(1 << (r-2)) if not (m & (m << 1))]

    @cache
    def gamma(q,s):
        flags, mu = [], []
        for z,rank in enumerate(ranks):
            F = [1] + [0]*((1 << max(0,rank-1))-1)
            mob = int(z == 0)
            for p,e,f,i,k,j,l in edges[z]:
                n = G(e,f,q)*G(i,k,q)*G(j,l,s)*q**((e-f)*k)*s**((e-f)*l)
                mob -= n*mu[p]
                if p:
                    bit = 1 << (ranks[p]-1)
                    for m,x in enumerate(flags[p]):
                        F[bit | m] += n*x
            flags.append(F)
            mu.append(mob)
        beta = flags[-1][:]
        for j in range(r-1):
            bit = 1 << j
            for m in range(len(beta)):
                if m & bit:
                    beta[m] -= beta[m ^ bit]
        g = [0]*(1+(r-1)//2)
        for m in stable:
            g[m.bit_count()] += beta[full ^ m]
        assert g[0] == (-1)**r * mu[-1]
        return tuple(g)

    def differences(row):
        out = []
        while row:
            out.append(row[0])
            row = [y-x for x,y in zip(row,row[1:])]
        return out

    # Along each flag the q-degrees telescope against C(e+i,2);
    # the s-degrees telescope against C(e+j,2). D is homogeneous
    # of degree 2 or 4 in gamma. These bounds include the truncated top.
    power = 2 if r == 6 else 4
    A, B = power*comb(h+a,2), power*comb(h+b,2)
    if h == 2:
        A, B = A+B, 0
    table = []
    for x in range(A+1):
        row = [disc(gamma(2+x, 2+(x if h == 2 else y))) for y in range(B+1)]
        table.append(differences(row))
    coeff = {(i,j):v for j in range(B+1)
             for i,v in enumerate(differences([row[j] for row in table])) if v}

    def reconstruct(x,y):
        return sum(c*comb(x,i)*comb(y,j) for (i,j),c in coeff.items())

    print("shape", (h,a,b,r), "types", len(types), flush=True)
    for q,s in ([(2,2),(3,3),(64,64)] if h == 2 else [(2,2),(2,4),(2,64),(8,128)]):
        g = gamma(q,s)
        D = disc(g)
        assert reconstruct(q-2,0 if h == 2 else s-2) == D
        print("fields", (q,s), "gamma", g, "D", D)
    print("Newton basis binom(q-2,i)*binom(s-2,j), second factor omitted for h=2:",
          "bidegree", (max(i for i,j in coeff),max(j for i,j in coeff)),
          "nonzero", len(coeff), "negative", sum(c<0 for c in coeff.values()),
          "minimum nonzero", min(coeff.values()), "constant", coeff[0,0], flush=True)
    if min(coeff.values()) < 0:
        fields = ([2**k for k in range(1,21)] if h == 1 else
                  [2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,127,256,1024])
        bad = [(q,s,gamma(q,s),disc(gamma(q,s))) for q in fields for s in fields
               if (q == s if h == 2 else q <= s) and disc(gamma(q,s)) <= 0]
        print("nonpositive field samples:", bad[:3], "count",len(bad), flush=True)

for t in [(0,4,4,6),(1,3,3,7),(1,4,4,7),(2,2,2,6)]:
    experiment(*t)
```

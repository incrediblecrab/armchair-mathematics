```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

# Same two supporting planes and pencil core. Allow h to vary around
# half density, to test the stronger bound B^2 >= 8AC on both sides.
# Quotient subspace types: zero, retained line, missing line, full.
O, R, N, V = range(4)
dim = (0, 1, 1, 2)
top = (3, 1, V, V)

def differences(xs):
    ans = []
    while xs:
        ans.append(xs[0])
        xs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(xs,xs[1:])]
    return ans

def rect(grid):
    rows = [differences(row) for row in grid]
    return list(zip(*(differences(list(col)) for col in zip(*rows))))

@cache
def coefficients(q,h):
    assert q >= 2 and 2 <= h <= q+1

    @cache
    def gauss(a,b):
        if not 0 <= b <= a:
            return 0
        if b == 0 or b == a:
            return 1
        return gauss(a-1,b-1)+q**b*gauss(a-1,b)

    @cache
    def below(S):
        a,c,L,Z = S
        # (image of rational subflat, its meet with Z, multiplicity)
        images = [(O,O,1)]
        if L == R:
            images += [(R,Z,1)]
        if L == V:
            images += [(V,Z,1)]
            if Z == V:
                images += [(R,R,h)]
            elif Z == R:
                images += [(R,R,1),(R,O,h-1)]
            else:
                images += [(R,O,h)]
        result = Counter()
        for l,J,w in images:
            j = dim[J]
            kernels = ([(O,1),(R,h),(N,q+1-h),(V,1)] if J == V
                       else [(O,1),(J,1)] if J != O else [(O,1)])
            for z,kernels_n in kernels:
                loss = j-dim[z]
                for cc in range(c+1):
                    for aa in range(cc,a-c+cc+1):
                        k = a-aa-c+cc
                        if loss <= k and kernels_n:
                            ways = (w*kernels_n*gauss(c,cc)*gauss(a-c,aa-cc)
                                    *q**((c-cc)*(aa-cc+j)+(a-aa)*(dim[l]-j))
                                    *prod(q**k-q**u for u in range(loss)))
                            result[aa,cc,l,z] += ways
        assert result[S] == 1
        return tuple(result.items())

    def single(m,n):
        @cache
        def lifts(S):
            a,c,L,Z = S
            b = c+dim[Z]
            I = (m,) if a == 3 else range(min(m,2-a)+1)
            J = (n,) if b == 3 else range(min(n,2-b)+1)
            return tuple((i,j,r) for i in I for j in J
                         if 0 < (r := a+dim[L]+i*(a<3)+j*(b<3)) < 5)

        @cache
        def flags(S,i,j,r):
            alpha = [1]+[0]*15
            for T,w in below(S):
                for ii,jj,t in lifts(T):
                    if t < r and ii <= i and jj <= j:
                        bit = 1 << (t-1)
                        child = flags(T,ii,jj,t)
                        count = w*comb(i,ii)*comb(j,jj)
                        for mask in range(bit):
                            alpha[bit+mask] += count*child[mask]
            return alpha

        b = flags(top,m,n,5).copy()
        for bit in (1,2,4,8):
            for mask in range(16):
                if mask & bit:
                    b[mask] -= b[mask^bit]
        return b[15], b[14]+b[13]+b[11], b[10]

    g = rect([[single(m,n) for n in range(3)] for m in range(3)])
    assert g[2][2] == (1,11,5)
    return g

def evaluate(g,m,n):
    return tuple(sum(comb(m,i)*comb(n,j)*g[i][j][k]
                     for i,j in product(range(3),repeat=2)) for k in range(3))

@cache
def margins(q,h):
    g = coefficients(q,h)
    def sample(m,n):
        a,b,c = evaluate(g,m,n)
        return b*b-4*a*c, b*b-8*a*c
    d = rect([[sample(m,n) for n in range(5)] for m in range(5)])
    return tuple(v for row in d for pair in row for v in pair)

# Each margin has total degree <=20 in the field/density parameters:
# graph counts are polynomial, and fixed-label flags are O(q^10)
# uniformly in h. Two extra total-degree shells check the truncation.
def certificate(name, parameters, one_variable=False):
    K = 22
    rows = []
    for u in range(K+1):
        row = [margins(*parameters(u,v))
               for v in range(1 if one_variable else K-u+1)]
        rows.append(differences(row))
    stats = [{},{}]
    for v in range(1 if one_variable else K+1):
        col = differences([row[v] for row in rows if v < len(row)])
        for u,vec in enumerate(col):
            for ell,value in enumerate(vec):
                if value:
                    i,j = divmod(ell//2,5)
                    stats[ell%2][u,v,i,j] = value
                    assert u+v <= 20
    for mult,d in zip((4,8),stats):
        neg = [(idx,val) for idx,val in d.items() if val < 0]
        print(name, "B^2-%dAC"%mult, "nonzero",len(d),"negative",len(neg),
              "constant",d[0,0,0,0],"min",min(d.values()),"first negative",neg[:2],
              flush=True)

# Low: h-1=d <= q/2. High: missing directions d=q+1-h <= q/2.
# d=0 on the high side is the full geometry, covered separately.
certificate("low", lambda u,v:(2+2*u+v,2+u))
certificate("high", lambda u,v:(2+2*u+v,2+u+v))
certificate("full", lambda u,v:(2+u,3+u), True)
print("q=2,h=2 Newton table, rows i and columns j:", coefficients(2,2))
for m,n in [(0,0),(1,1),(2,2),(4,7)]:
    a,b,c = evaluate(coefficients(2,2),m,n)
    print("q=2,h=2,m,n:",m,n,"Gamma:",(a,b,c),"D:",b*b-4*a*c)
```

```python
from math import comb
from fractions import Fraction
from itertools import groupby

def augmented(d, lower):
    if d == 0:
        return [1]
    F = [0]*(d+1)
    for h, mult, A in lower:
        w = (-1)**(h+1)*mult
        for j,a in enumerate(A):
            for k in range(h+1):
                F[j+k] += w*a
    return F

def chow(r, Ftop, lower):
    H = Ftop.copy()
    for h, mult, A in lower:
        for j,a in enumerate(A):
            H[j+h] += (-1)**h*mult*a
    assert H.pop() == 0 and H == H[::-1]
    return tuple(H)

def gamma(H):
    residual = list(H)
    D = len(H)-1
    G = []
    for j in range(1+D//2):
        v = residual[j]
        G.append(v)
        for k in range(D-2*j+1):
            residual[j+k] -= v*comb(D-2*j,k)
    assert not any(residual)
    return tuple(G)

def one_line(n,m):
    def rk(i,j):
        return i+j-3+min(3,min(2,m-i)+n-m-j)
    flats = sorted((rk(i,j),i,j) for i in range(m+1) for j in range(n-m+1)
                   if (i==m or rk(i+1,j)>rk(i,j))
                   and (j==n-m or rk(i,j+1)>rk(i,j)))
    rows = []
    for d,i,j in flats:
        lower = [(d-e,comb(i,u)*comb(j,v),A) for e,u,v,A in rows if u<=i and v<=j]
        A = augmented(d,lower)
        if d==n-3:
            return gamma(chow(d,A,lower))
        rows.append((d,i,j,A))

def signed_min(B, base, changes):
    dp = [0]*(B+1)
    for w,c in changes:
        for b in range(w,B+1):
            dp[b] = min(dp[b],dp[b-w]+c)
    return base+dp[B]

def evaluate(G,z):
    p,q = -z.numerator,z.denominator
    g = len(G)-1
    return sum(a*p**j*q**(g-j) for j,a in enumerate(G))

def check_oracle(n,lines):
    blocks = [sum(1<<i for i in L) for L in lines]
    assert all((u&v).bit_count()<=1 for i,u in enumerate(blocks) for v in blocks[:i])
    E = (1<<n)-1
    def rkN(s):
        if s.bit_count()<=2:
            return s.bit_count()
        return 2 if any((s & b)==s for b in blocks) else 3
    rank = [s.bit_count()-3+rkN(E^s) for s in range(E+1)]
    F = {}
    for s,d in enumerate(rank):
        if any(rank[s|1<<i]==d for i in range(n) if not s>>i&1):
            continue
        lower = []
        u = s
        while u:
            u = (u-1)&s
            if u in F:
                lower.append((d-rank[u],1,F[u]))
        F[s] = augmented(d,lower)
        if s==E:
            return chow(d,F[s],lower)

for n in range(10,15):
    base = one_line(n,0)
    delta = {m:tuple(a-b for a,b in zip(one_line(n,m),base)) for m in range(3,n)}
    g, B = len(base)-1,comb(n,2)
    if n==10:
        L = [(0,1,2,3,4),(0,5,6,7),(1,5,8),(2,6,9),(3,7,8),(4,5,9)]
        K = [(0,1,2,3,4),(5,6,7,8)]+[(i,i+5,9) for i in range(4)]
        h1,h2 = check_oracle(n,L),check_oracle(n,K)
        prediction = tuple(a+sum(delta[len(b)][j] for b in L) for j,a in enumerate(base))
        assert h1==h2 and gamma(h1)==prediction
        print("mixed oracle checks (meeting vs disjoint 4- and 5-lines):",h1,prediction)
    def bound(f,sgn):
        return signed_min(B,sgn*f(base),
                          [(comb(m,2),sgn*f(G)) for m,G in delta.items()])
    points = sorted({Fraction(1,i) for i in range(1,1025)} |
                    {Fraction(i,j) for i in range(1,17) for j in range(1,17)})
    strict = []
    for z in points:
        f = lambda G: evaluate(G,z)
        lo = bound(f,1)
        if lo>0:
            strict.append((1,z,lo))
        else:
            neg_hi = bound(f,-1)
            if neg_hi>0:
                strict.append((-1,z,neg_hi))
    groups = [list(rows) for _,rows in groupby(strict,key=lambda row:row[0])]
    assert [rows[0][0] for rows in groups] == [(-1)**j for j in range(g+1)]
    picks = [min(rows,key=lambda a:(max(a[1].numerator,a[1].denominator),
                                      a[1].denominator,a[1].numerator))
             for rows in groups[1:-1]]
    margins = [bound(lambda G:G[0],1)]+[row[2] for row in picks]+[bound(lambda G:G[-1],1)]
    assert min(margins)>0
    print("n",n,"degree",g,"common separator magnitudes",[str(row[1]) for row in picks],
          "exact minimum signed values (0, separators denominator-cleared, leading):",margins,
          flush=True)
```

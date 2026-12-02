```python
from math import comb, factorial, gcd

def pencil_gammas(p, R):
    G = [[0]*(R+1) for _ in range(R+1)]
    powers = [p**i for i in range(R+1)]
    full = [[1]]
    for n in range(R+1):
        G[n][0] = 1
        for j in range(1,n+1):
            G[n][j] = G[n-1][j] + powers[n-j]*G[n-1][j-1]
        if n == 0:
            continue
        rows = [[0]*n + [(-1)**n] for _ in range(3)]
        for j in range(1,n+1):
            t, u = G[n][j], G[n-1][j]
            v = G[n-2][j] if n >= 2 else 0
            counts = (t, t-u, t-(p-1)*u+(p-2)*v)
            # H* = ((F*)^{-1})^{-1} (zeta^rev)^sgn, Props. 4.6-4.7.
            lower = full[n-j]
            window = 0
            for k in range(len(lower)+j):
                if k < len(lower):
                    window += lower[k]
                if k > j:
                    window -= lower[k-j-1]
                weight = (-1)**(j+1)*window
                for row, count in zip(rows,counts):
                    row[k] += count*weight
        assert all(row[n] == 0 and row[:n] == row[n-1::-1] for row in rows)
        full.append(rows[0][:n])
        if n >= 6:
            ends = []
            for row in rows[1:]:
                g = []
                for i in range((n-1)//2+1):
                    g.append(row[i] - sum(c*comb(n-1-2*j,i-j) for j,c in enumerate(g)))
                assert min(g)>0
                ends.append(g)
            yield n, ends

def sign(x):
    return (x>0)-(x<0)

def variations(C):
    s = [sign(x) for x in C if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

def halves(C):
    m = len(C)-1
    L,R = [],[]
    for k in range(m+1):
        L.append(C[0] << (m-k))
        R.append(C[-1] << (m-k))
        C = [a+b for a,b in zip(C,C[1:])]
    return L,R[::-1]

def common_sign_changes(g,h,p):
    # Bernstein coefficients on [0,1] after t=-pu/(1-u).
    # Common alternating signs certify the entire affine segment in d.
    m = len(g)-1
    def bern(v):
        c = gcd(*v)
        return [(x//c)*(-p)**j*factorial(j)*factorial(m-j)
                for j,x in enumerate(v)]
    signs = []
    def add(a,b):
        if a*b>0 and (not signs or sign(a)!=signs[-1]):
            signs.append(sign(a))
    def visit(A,B,depth):
        add(A[0],B[0])
        va,vb = variations(A),variations(B)
        if va==vb==0:
            add(next(v for v in A if v),next(v for v in B if v))
        elif depth<36 and not (
            all((A[0],A[-1],B[0],B[-1])) and
            (va+vb==1 or (va==vb==1 and sign(A[0])==sign(B[0])))
        ):
            L,R = halves(A)
            S,T = halves(B)
            visit(L,S,depth+1)
            visit(R,T,depth+1)
        add(A[-1],B[-1])
    visit(bern(g),bern(h),0)
    return len(signs)-1

primes = [2,3,5,7,11,17,31,61,127,251,1009,10007,65537]
R = 40
triples = pairs = 0
for p in primes:
    missing = []
    for r,(g,h) in pencil_gammas(p,R):
        got = common_sign_changes(g,h,p)
        if got == (r-1)//2:
            triples += p-1
            pairs += 1
        else:
            missing.append((r,got))
    print("p",p,"certified ranks",R-5-len(missing),"unresolved (rank,changes)",missing,flush=True)
print("certified (p,r) pairs",pairs,"admissible integer triples",triples,flush=True)
```

```python
from math import comb, gcd

# Extend the pencil test to unbounded prime fields at higher ranks.
# Certify signs on the integer ray p >= P by forward differences at P.
P, R = 257, 24
Dmax = comb(R, 2) + (R-1)//2

def endpoints(p):
    G = [[0]*(R+1) for _ in range(R+1)]
    powers = [p**i for i in range(R+1)]
    full = [[1]]
    out = {}
    for n in range(R+1):
        G[n][0] = 1
        for j in range(1,n+1):
            G[n][j] = G[n-1][j] + powers[n-j]*G[n-1][j-1]
        if not n:
            continue
        rows = [[0]*n+[(-1)**n] for _ in range(3)]
        for j in range(1,n+1):
            t, u = G[n][j], G[n-1][j]
            core = G[n-2][j] if n>=2 else 0
            counts = (t,t-u,t-(p-1)*u+(p-2)*core)
            lower = full[n-j]
            window = 0
            for k in range(len(lower)+j):
                if k<len(lower):
                    window += lower[k]
                if k>j:
                    window -= lower[k-j-1]
                w = (-1)**(j+1)*window
                for row,c in zip(rows,counts):
                    row[k] += c*w
        assert all(v[-1]==0 and v[:-1]==v[-2::-1] for v in rows)
        full.append(rows[0][:-1])
        if n>=8:
            out[n] = []
            for v in rows[1:]:
                g = []
                for i in range((n-1)//2+1):
                    g.append(v[i]-sum(c*comb(n-1-2*j,i-j) for j,c in enumerate(g)))
                out[n].append([c*(-p)**j for j,c in enumerate(g)])
    return out

small = [p for p in range(2,P) if all(p%q for q in range(2,1+int(p**0.5)))]
values = {p:endpoints(p) for p in small+list(range(P,P+Dmax+2))}

def primitive(row):
    c = gcd(*row)
    return [v//c for v in row] if c else None

def differences(r):
    # For rank n each H coefficient has p-degree <= binom(n,2):
    # deg N_j <= j(n-j), and j(n-j)+binom(n-j,2) <= binom(n,2).
    # Substitution t=-pu/(1-u) adds at most m to the p-degree.
    D = comb(r,2)+(r-1)//2
    bases, other = [],[]
    for end in (0,1):
        rows = [values[p][r][end] for p in range(P,P+D+2)]
        order = 0
        while rows:
            v = primitive(rows[0])
            if v:
                assert order<=D
                (bases if order==0 else other).append(v)
            rows = [[b-a for a,b in zip(u,w)] for u,w in zip(rows,rows[1:])]
            order += 1
    return bases, other[::-1]

def witnesses(bases, other, L):
    # A sign is certified if both endpoint values have that strict sign and
    # every higher Newton coefficient has that weak sign. At u=1 we use
    # the homogeneous polynomial value, i.e. the sign at negative infinity.
    m = len(bases[0])-1
    want, found = 1,[]
    for i in range(L+1):
        w = [i**j*(L-i)**(m-j) for j in range(m+1)]
        def val(row):
            return sum(c*k for c,k in zip(row,w))*want
        if all(val(v)>0 for v in bases) and all(val(v)>=0 for v in other):
            found.append(i)
            want = -want
            if len(found)==m+1:
                return found
    return found

all_fields = []
for r in range(8,R+1):
    m = (r-1)//2
    bases, diff = differences(r)
    for L in (1024,8192,65536):
        big = witnesses(bases,diff,L)
        if len(big)==m+1:
            break
    small_miss = []
    for p in small:
        for K in (512,4096,32768):
            if len(witnesses(values[p][r],[],K))==m+1:
                break
        else:
            small_miss.append(p)
    ray = len(big)==m+1
    if ray and not small_miss:
        all_fields.append(r)
    print("rank",r,"unbounded ray p>=257",ray,
          "small primes unresolved",small_miss,
          "ray witness indices/grid",(big,L) if r in (8,R) or not ray else "certified",
          flush=True)
print("pencil ranks certified for every admissible prime and deletion count:",all_fields)
```

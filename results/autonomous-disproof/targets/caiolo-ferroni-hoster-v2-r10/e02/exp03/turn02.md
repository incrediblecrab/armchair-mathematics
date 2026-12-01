```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, gcd, prod

types = [(d,h,e) for d in range(11) for h in range(d+1)
         for e in ((1,2) if h else (1,))]
ambient, points, spans = {}, {}, {}
for T in types:
    d,h,e = T
    # Count projective normals vanishing on the radical, grouped by support.
    # The inverse nonsingular diagonal is the same diagonal over F_3.
    c = [0,0,0]
    if h:
        for k in range(h):
            m = comb(h-1,k) * 2**k
            c[k % 3] += m
            c[(k+e) % 3] += 2*m
        c[0] -= 1
        assert all(v % 2 == 0 for v in c)
        c = [v//2 for v in c]
    points[T] = 3**(d-h)*c[1]
    adj = Counter()
    for m,k,u in (((3**d-3**h)//2,h,e), (c[0],h-2,(-e)%3),
                  (c[1],h-1,e), (c[2],h-1,(2*e)%3)):
        if m:
            adj[d-1,k,u] += m
    assert sum(adj.values()) == (3**d-1)//2
    spans[T] = all(points[S] < points[T] for S in adj)
    assert spans[T] == (d == 0 or h >= 3 or (h in (1,2) and e == 1))

    col = Counter()
    for S,m in adj.items():
        for U,z in ambient[S].items():
            col[U] += m*z
    for U in col:
        div = (3**(d-U[0])-1)//2
        assert col[U] % div == 0
        col[U] //= div
    col[T] = 1
    for k in range(d+1):
        assert sum(z for U,z in col.items() if U[0] == k) == (
            prod(3**(d-i)-1 for i in range(k)) //
            prod(3**(k-i)-1 for i in range(k)))
    ambient[T] = col

F = [T for T in types if spans[T]]
r = [T[0] for T in F]
Z = [[ambient[T][S] for T in F] for S in F]
assert Z[1] == [points[T] for T in F]
M = [[0]*len(F) for _ in F]
H = []
for j,T in enumerate(F):
    M[j][j] = 1
    out = [0]*r[j] if j else [1]
    for i in range(j):
        if not Z[i][j]:
            continue
        M[i][j] = -sum(M[i][k]*Z[k][j] for k in range(i,j))
        gap = r[j]-r[i]
        c = [0]*(gap+1)
        for k in range(i,j+1):
            c[r[k]-r[i]] += M[i][k]*Z[k][j]
        assert sum(c) == 0
        b = 0
        for a in range(gap):
            b -= (-1)**gap*c[a]
            for m,v in enumerate(H[i]):
                out[a+m] += b*v
    assert out == out[::-1] and out[0] == (-1)**r[j]*M[0][j]
    H.append(out)

# Independent flag-h calculation from chains of spanned endpoints.
flags = {}
G = {}
for j,T in enumerate(F):
    n,h,e = T
    d = max(n-1,0)
    f = [1]
    for mask in range(1,1<<d):
        k = mask.bit_length()
        rest = mask ^ (1<<(k-1))
        f.append(sum(z*flags[S][rest] for S,z in ambient[T].items()
                     if S[0] == k and spans[S]))
    flags[T] = f
    if n not in (9,10) or h < 6:
        continue
    beta = f.copy()
    for i in range(d):
        for m in range(1<<d):
            if m & (1<<i):
                beta[m] -= beta[m^(1<<i)]
    g = [0]*5
    for s in range(1<<(d-1)):
        if not s & (s<<1):
            g[s.bit_count()] += beta[((1<<d)-1)^s]
    check = [0]*(d+1)
    for k,v in enumerate(g):
        for a in range(d-2*k+1):
            check[k+a] += v*comb(d-2*k,a)
    assert check == H[j] and min(g) > 0
    G[T] = g

def det(A,I):
    return sum((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
               * prod(A[i][j] for i,j in zip(I,p)) for p in permutations(I))

positive = 0
for T,g in G.items():
    # Scale the roots by a>0 to obtain integral, monic Newton identities.
    primitive = [v//gcd(*g) for v in g]
    a = primitive[4]
    b = [1]+[primitive[4-i]*a**(i-1) for i in range(1,5)]
    s = [4]
    for k in range(1,7):
        s.append(-sum(b[i]*s[k-i] for i in range(1,min(4,k-1)+1))
                 - (k*b[k] if k <= 4 else 0))
    A = [[s[i+j] for j in range(4)] for i in range(4)]
    minors = [(I,det(A,I)) for m in range(1,5) for I in combinations(range(4),m)]
    positive += sum(v>0 for I,v in minors)
    print(T, "points", points[T], "G ascending", g, "positive minors",
          sum(v>0 for I,v in minors))
    for I,v in minors:
        if v < 0:
            print("COUNTEREXAMPLE", T, "H* ascending", H[F.index(T)],
                  "indices", I, "unscaled determinant", Fraction(v,a**(2*sum(I))))
            break
print("Positive principal minors:", positive, "/", 15*len(G))

def cleared(g,p):
    return sum(v*p.numerator**i*p.denominator**(4-i) for i,v in enumerate(g))

if positive == 15*len(G):
    mesh = sorted({Fraction(-a,b) for a in range(1,151) for b in range(1,33)})
    for ranks in ((9,10),(9,),(10,)):
        keys = [T for T in G if T[0] in ranks]
        probes, margins = [], []
        for p in mesh:
            sign = (-1,1,-1)[len(probes)]
            margin = min(sign*cleared(G[T],p) for T in keys)
            if margin > 0:
                probes.append(p)
                margins.append(margin)
                if len(probes) == 3:
                    break
        if len(probes) == 3:
            print("Ranks", ranks, "separators", list(map(str,probes)),
                  "minimum sign-adjusted cleared evaluations", margins)
            if ranks == (9,10):
                break
```

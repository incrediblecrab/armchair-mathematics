```python
from math import comb, gcd, prod
from fractions import Fraction
from itertools import combinations, permutations

Z, pts, flat = {}, {}, {}
for d in range(11):
    for h in range(d+1):
        for e in ((1,2) if h else (1,)):
            T = (d,h,e)
            c = [1,0,0]
            for a in ([1]*(h-1)+[e] if h else []):
                c = [c[i]+2*c[(i-a)%3] for i in range(3)]
            c[0] -= 1
            assert all(v%2 == 0 for v in c)
            c = [v//2 for v in c]
            pts[T] = 3**(d-h)*c[1]
            z = {}
            flat[T] = True
            for m,k,u in (((3**d-3**h)//2,h,e), (c[0],h-2,(-e)%3),
                          (c[1],h-1,e), (c[2],h-1,(2*e)%3)):
                if not m:
                    continue
                W = (d-1,k,u)
                flat[T] &= pts[W] < pts[T]
                for S,v in Z[W].items():
                    z[S] = z.get(S,0)+m*v
            for S,v in z.items():
                q,rem = divmod(v,(3**(d-S[0])-1)//2)
                assert rem == 0
                z[S] = q
            z[T] = 1
            assert z[(0,0,1)] == 1
            Z[T] = z

# M[T][S] sums mu(U,T) over all lower flats U of type S.
M,H,G = {},{},{}
for T,z in Z.items():
    if not flat[T]:
        continue
    n,h,e = T
    c = {}
    for W,m in z.items():
        if W == T or not flat[W]:
            continue
        for S,v in M[W].items():
            if S not in c:
                c[S] = [0]*(n-S[0])
            c[S][W[0]-S[0]] += v*m
    M[T] = {S:-sum(v) for S,v in c.items()}
    M[T][T] = 1
    out = [0]*n if n else [1]
    for S,v in c.items():
        # Missing highest coefficient of chi^rev is M[T][S].
        # Division by x-1 uses only the proper prefix sums.
        b = 0
        for i,w in enumerate(v):
            b -= (-1)**len(v)*w
            for j,y in enumerate(H[S]):
                out[i+j] += b*y
    H[T] = out
    assert out == out[::-1] and out[0] == (-1)**n*M[T][(0,0,1)]
    if n in (9,10) and h >= 6:
        g,rem = [],out[:]
        for j in range(5):
            g.append(rem[j])
            for i in range(n-2*j):
                rem[i+j] -= g[-1]*comb(n-1-2*j,i)
        assert not any(rem) and min(g)>0
        G[T] = g

def det(A,I):
    return sum((-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:]) *
               prod(A[i][j] for i,j in zip(I,p)) for p in permutations(I))

positive = 0
for T,g in G.items():
    v = [x//gcd(*g) for x in g]
    a = v[-1]
    b = [1]+[v[4-i]*a**(i-1) for i in range(1,5)]
    s = [4]
    for k in range(1,7):
        s.append(-sum(b[i]*s[k-i] for i in range(1,min(k-1,4)+1))
                 -(k*b[k] if k<=4 else 0))
    A = [[s[i+j] for j in range(4)] for i in range(4)]
    minors = [(I,det(A,I)) for k in range(1,5) for I in combinations(range(4),k)]
    pos = sum(v>0 for I,v in minors)
    positive += pos
    print(T, "points", pts[T], "G ascending", g, "positive minors", pos)
    for I,v in minors:
        if v<0:
            print("COUNTEREXAMPLE", T, "H* ascending", H[T], "indices", I,
                  "determinant for unscaled G", Fraction(v,a**(2*sum(I))))
            break
print("Positive principal minors:",positive,"/",15*len(G))

mesh = sorted({Fraction(-a,b) for a in range(1,101) for b in range(1,31)})
for ranks in ((9,10),(9,),(10,)):
    group = [g for T,g in G.items() if T[0] in ranks]
    probes = []
    for p in mesh:
        sign = (-1,1,-1)[len(probes)]
        margin = min(sign*sum(v*p.numerator**i*p.denominator**(4-i)
                              for i,v in enumerate(g)) for g in group)
        if margin>0:
            probes.append((str(p),margin))
            if len(probes)==3:
                break
    if len(probes)==3:
        print("Ranks",ranks,"common separators and minimum signed cleared values",probes)
        if ranks==(9,10):
            break
```

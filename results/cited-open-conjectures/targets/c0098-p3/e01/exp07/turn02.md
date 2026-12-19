```python
from itertools import combinations
from collections import Counter
from sympy import primerange, divisors, factorint

def check(p):
    n = next(a for a in range(2, p) if pow(a, (p-1)//2, p) == p-1)
    def mul(x, y):
        a,b = x; c,d = y
        return ((a*c+n*b*d)%p, (a*d+b*c)%p)
    def div(x, y):
        a,b = y
        t = pow((a*a-n*b*b)%p, -1, p)
        return mul(x, (a*t, -b*t))
    def power(x, k):
        v = (1,0)
        while k:
            if k & 1:
                v = mul(v,x)
            x = mul(x,x)
            k //= 2
        return v
    def direction(A, B):
        v = tuple((b-a)%p for a,b in zip(A,B))
        t = pow(next(x for x in v if x), -1, p)
        return tuple(x*t%p for x in v)
    def det(A,B,C,D):
        x,y,z = [tuple(b-a for a,b in zip(A,Q)) for Q in (B,C,D)]
        return (x[0]*(y[1]*z[2]-y[2]*z[1]) +
                x[1]*(y[2]*z[0]-y[0]*z[2]) +
                x[2]*(y[0]*z[1]-y[1]*z[0]))%p

    one = (1,0)
    factors = tuple(factorint(p+1))
    g = next(v for x in range(p) for v in [div((x,1),(x,-1))]
             if all(power(v,(p+1)//q) != one for q in factors))
    params = sets = punctures = 0
    for m in divisors(p+1):
        m = int(m)
        d = (p+1)//m
        if not 2 <= d < m or (d%2 and m%2):
            continue
        params += 1
        H = [power(g,d*i) for i in range(m)]
        points = {}
        for a,(x,y) in enumerate(H[1:], 1):
            c = div((2,0),(x-1,y))
            assert c[0] == p-1
            points[a] = [(c[1], *mul(c,h)) for h in H]
        for half in combinations(range(1,(m-1)//2+1),d//2):
            R = sorted([*half, *(m-a for a in half),
                        *([m//2] if d%2 else [])])
            sets += 1
            for i in R:
                punctures += 1
                # points[a][b] is on L_b and M_(b-a), with indices mod m.
                # Delete points[i][0]. Choose an intact L_b avoiding one
                # surviving point on the punctured M_(-i).
                j = next(a for a in R if a != i)
                b = next(b for b in range(m) if b not in (0,(j-i)%m))
                L = [points[a][b] for a in R]
                cert = {direction(L[0],L[1])}
                for k in range(m):
                    a = next(a for a in R if (k+a)%m != b
                             and (a,(k+a)%m) != (i,0))
                    Q = points[a][(k+a)%m]
                    cert.update(direction(Q,A) for A in L)
                assert len(cert) == p+2, (p,m,R,i,len(cert))
                if p == 5 and i == R[0]:
                    S = [points[a][h] for a in R for h in range(m)
                         if (a,h) != (i,0)]
                    counts = Counter(direction(A,B) for A,B in combinations(S,2))
                    tet = next(t for t in combinations(S,4) if det(*t))
                    print("p=5: u^2, H, R(exponents), deleted:", n,H,R,points[i][0])
                    print("survivors:", S)
                    print("normalized directions and pair multiplicities:", sorted(counts.items()))
                    print("affine determinant:", tet, det(*tet))
    return params,sets,punctures

primes = list(map(int,primerange(5,128)))
totals = [sum(col) for col in zip(*(check(p) for p in primes))]
print("primes, (p,m) pairs, R sets, normalized punctures:", len(primes), *totals)
print("Every puncture yielded p+2 distinct directions using only the selected chords.")
```

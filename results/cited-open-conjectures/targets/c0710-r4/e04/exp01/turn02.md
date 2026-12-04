```python
from math import gcd, isqrt, prod
from fractions import Fraction
from itertools import combinations
from sympy import factorint

cases = [
    (44, (44,40,14), (0,2)),
    (52, (52,50,36), (0,3)),
    (53, (51,49,37), (1,3)),
    (59, (43,31,29), (2,1)),
]

def insert(v, basis):
    for k in sorted(basis, reverse=True):
        if (v >> k) & 1:
            v ^= basis[k]
    if not v:
        return False
    basis[v.bit_length()-1] = v
    return True

def ratroot(z):
    if z < 0:
        return None
    n, d = isqrt(z.numerator), isqrt(z.denominator)
    return Fraction(n,d) if n*n == z.numerator and d*d == z.denominator else None

K = {0,1,2,6,8,14,15,29,42,44,45,51,52}
def scan57(x):
    A, B = x.numerator, x.denominator
    groups, zeros = {}, []
    for j in range(57):
        n = A + B*j
        if n == 0:
            zeros.append(j)
            continue
        t = (1 if n > 0 else -1) * prod(int(p) for p,v in factorint(abs(n)).items() if v%2)
        groups.setdefault(t, []).append(j)
    hits = {t:sorted(J+zeros) for t,J in groups.items()}
    t = max(hits, key=lambda t:len(hits[t]))
    a,q = t*A,t*B
    assert hits[t] == [j for j in range(57) if a+q*j >= 0 and isqrt(a+q*j)**2 == a+q*j]
    return (len(hits[t]), a, q, hits[t], any(K <= set(J) for J in hits.values()))

def run(s,D,recip,upper):
    c = [d*d for d in D]
    P = prod(c)
    raw = sorted([-P//z for z in c] if recip else c)
    shift = raw[0]
    g = gcd(raw[1]-shift, raw[2]-shift)
    scale = prod(int(p)**(int(v)//2) for p,v in factorint(g).items())
    e = tuple((z-shift)//scale**2 for z in raw)
    bad = sorted({2} | {int(p) for i,j in combinations(e,2) for p in factorint(j-i)})
    width = 1+len(bad)
    def sc(z):
        assert z
        v, z = int(z<0), abs(z)
        for k,p in enumerate(bad,1):
            while z%p == 0:
                v ^= 1<<k
                z //= p
        assert isqrt(z)**2 == z
        return v
    basis = {}
    for r in e:
        w = [r-j if r != j else prod(r-h for h in e if h != r) for j in e[:2]]
        insert(sc(w[0]) | (sc(w[1]) << width), basis)
    assert len(basis) == 2
    witnesses, admissible, testedU = [], {}, set()

    def checkU(U):
        if U in testedU:
            return
        testedU.add(U)
        R = ratroot(U)
        if R is None or U == 0 or any(U <= z or ratroot(U-z) is None for z in c):
            return
        for sign in (-1,1):
            x = (sign*R-s)/2
            admissible[x] = scan57(x)

    if not upper:
        for i,r in enumerate(e):
            rawx = shift+scale**2*r
            U = Fraction(-P,rawx) if recip else Fraction(rawx)
            checkU(U)
            print("torsion",s,"H" if recip else "U","(X,Y)=",(r,0),
                  "U=",U,"U-d^2=",tuple(U-z for z in c))
        print("plus O; strictly admissible finite U:",admissible)
        return

    def point(m,b,y):
        assert gcd(m,b) == 1 and y*y == prod(m-b*b*r for r in e)
        z = Fraction(shift*b*b + scale**2*m, b*b)
        if not recip or z:
            checkU(-P/z if recip else z)
        v = sc(m) | (sc(m-b*b*e[1]) << width)
        if insert(v,basis):
            witnesses.append((m,b,y,v))

    if recip:
        m = -shift//scale**2
        assert m*scale**2 == -shift
        y = isqrt(prod(m-r for r in e))
        point(m,1,y)

    # In lowest terms X=m/b², the squarefree part of positive m divides rad(e1*e2).
    lambdas = [1]
    for p in factorint(e[1]*e[2]):
        lambdas += [int(p)*a for a in lambdas]
    sq64 = {i*i%64 for i in range(64)}
    for b in range(1,33):
        if len(basis) == upper+2:
            break
        f,h = b*b*e[1],b*b*e[2]
        for a in sorted(lambdas):
            if len(basis) == upper+2:
                break
            if gcd(a,b) != 1:
                continue
            for u in range(1,2049):
                m = a*u*u
                n = a*(m-f)*(m-h)
                if n <= 0 or n%64 not in sq64:
                    continue
                v = isqrt(n)
                if v*v == n and gcd(u,b) == 1:
                    point(m,b,u*v)
                    if len(basis) == upper+2:
                        break
    print(s,"H" if recip else "U","roots",e,"rank interval",(len(basis)-2,upper),
          "independent witnesses (m,b,y,v) for (X,Y)=(m/b²,y/b³):",witnesses,
          "admissible ratios seen:",admissible,flush=True)

for s,D,bounds in cases:
    for recip,upper in enumerate(bounds):
        run(s,D,recip,upper)
```

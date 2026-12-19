```python
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint

K = frozenset([0,1,2,6,8,14,15,29,42,44,45,51,52])
cases = {44:(44,40,14), 52:(52,50,36), 53:(51,49,37), 59:(43,31,29)}

def ratroot(z):
    z = Fraction(z)
    if z < 0:
        return None
    n, d = isqrt(z.numerator), isqrt(z.denominator)
    return Fraction(n,d) if n*n == z.numerator and d*d == z.denominator else None

def scan57(x):
    A,B = x.numerator,x.denominator
    groups,zero = {},[]
    for j in range(57):
        n = A+B*j
        if n == 0:
            zero.append(j)
            continue
        t = (1 if n > 0 else -1)*prod(int(p) for p,v in factorint(abs(n)).items() if v%2)
        groups.setdefault(t,[]).append(j)
    t = max(groups,key=lambda t:len(groups[t]))
    a,q = t*A,t*B
    J = sorted(groups[t]+zero)
    assert J == [j for j in range(57) if a+q*j >= 0 and isqrt(a+q*j)**2 == a+q*j]
    return a,q,J

def finish(s,recip,upper):
    c = [d*d for d in cases[s]]
    P = prod(c)
    raw = sorted([-P//z for z in c] if recip else c)
    shift = raw[0]
    scale = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(raw[1]-shift,raw[2]-shift)).items())
    e = tuple((z-shift)//scale**2 for z in raw)
    bad = sorted({2} | {int(p) for i,j in combinations(e,2) for p in factorint(j-i)})
    width = 1+len(bad)
    def sc(z):
        assert z
        ans,z = int(z<0),abs(z)
        for k,p in enumerate(bad,1):
            while z%p == 0:
                ans ^= 1<<k
                z //= p
        assert isqrt(z)**2 == z
        return ans
    basis = {}
    def insert(v):
        for k in sorted(basis,reverse=True):
            if (v>>k)&1:
                v ^= basis[k]
        if v:
            basis[v.bit_length()-1] = v
        return bool(v)
    tors = []
    for r in e[:2]:
        z = [r-j if r != j else prod(r-h for h in e if h != r) for j in e[:2]]
        v = sc(z[0]) | (sc(z[1]) << width)
        tors.append(v)
        assert insert(v)
    witnesses,admissible,seen = [],{},set()
    def point(m,b,y):
        assert gcd(m,b) == 1 and y*y == prod(m-b*b*r for r in e)
        z = Fraction(shift*b*b + scale**2*m,b*b)
        if z or not recip:
            U = -P/z if recip else z
            if U not in seen:
                seen.add(U)
                R = ratroot(U)
                if R and all(U > j and ratroot(U-j) is not None for j in c):
                    for sign in (-1,1):
                        x = (sign*R-s)/2
                        admissible[x] = scan57(x)
        v = sc(m) | (sc(m-b*b*e[1]) << width)
        if insert(v):
            witnesses.append((m,b,y,v))
    if recip:
        X = Fraction(-shift,scale**2)
        b = isqrt(X.denominator)
        assert b*b == X.denominator
        Ynum = Fraction(P*b**3,scale**3)
        assert Ynum.denominator == 1
        point(X.numerator,b,Ynum.numerator)
    lam = [1]
    for p in factorint(e[1]*e[2]):
        lam += [int(p)*a for a in lam]
    lam.sort()
    mod = 64*9*5
    sq = {i*i%mod for i in range(mod)}
    for b in range(1,65):
        if len(basis) == upper+2:
            break
        f,h = b*b*e[1],b*b*e[2]
        for a in lam:
            if len(basis) == upper+2:
                break
            if gcd(a,b) != 1:
                continue
            for u in range(1,2049):
                m = a*u*u
                n = a*(m-f)*(m-h)
                if n <= 0 or n%mod not in sq:
                    continue
                v = isqrt(n)
                if v*v == n and gcd(u,b) == 1:
                    point(m,b,u*v)
                    if len(basis) == upper+2:
                        break
    print(s,"H" if recip else "U","shift,scale,roots",shift,scale,e,
          "squareclass primes",bad,"2-torsion masks",tors,
          "witnesses (m,b,y,mask)",witnesses,"rank interval",(len(basis)-2,upper),
          "admissible finite x tested",admissible,flush=True)

finish(53,True,3)
finish(59,False,2)
finish(59,True,1)

forbidden = {}
for s in (44,52):
    D = cases[s]
    S = frozenset((s+sign*d)//2 for d in D for sign in (-1,1))
    for U in sorted(d*d for d in D):
        vals = tuple(U-d*d for d in D)
        assert any(ratroot(z) is None for z in vals)  # also rejects allowing zero
        print("branch test even allowing zero:",s,U,vals)
    norm = frozenset(i-min(S) for i in S)
    assert norm == frozenset(max(norm)-i for i in norm)
    assert gcd(*norm) == 1 and 2*max(norm)>56
    embeddings = [frozenset(j+i for i in norm) for j in range(57-max(norm))]
    for T in embeddings:
        forbidden[T] = s
    print("forbidden:",s,sorted(S),"translations in 0..56",len(embeddings),
          "contained in K",[sorted(T) for T in embeddings if T<=K])
print("distinct forbidden sextuples",len(forbidden),
      "K independently excluded by sums",sorted({s for T,s in forbidden.items() if T<=K}))
```


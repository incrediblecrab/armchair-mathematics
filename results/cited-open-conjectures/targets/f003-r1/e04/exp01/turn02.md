```python
from itertools import product
from math import gcd
from sympy import Poly, symbols

X = symbols("X")

def field(r, n):
    Q = r**n
    def add(a, b):
        if r == 2:
            return a ^ b
        c, k = 0, 1
        while a or b:
            c += k*((a % r + b % r) % r)
            a, b, k = a//r, b//r, k*r
        return c
    for v in product(range(r), repeat=n):
        if not v[0] or not Poly(X**n + sum(c*X**i for i,c in enumerate(v)),
                                X, modulus=r).is_irreducible:
            continue
        red = [sum(((-j*c) % r)*r**i for i,c in enumerate(v)) for j in range(r)]
        logs, exp, a = [-1]*Q, [], 1
        while logs[a] < 0:
            logs[a] = len(exp)
            exp.append(a)
            a = add((r*a) % Q, red[a//(Q//r)])
        if len(exp) == Q-1:
            break
    else:
        raise AssertionError("no primitive polynomial")
    def mul(a,b):
        return exp[(logs[a]+logs[b]) % (Q-1)] if a and b else 0
    def pw(a,e):
        if not a:
            assert e >= 0
            return int(e == 0)
        return exp[(logs[a]*e) % (Q-1)]
    return v+(1,), add, mul, pw

# In G2 the short root (1,1) and its exceptional-isogeny partner
# (3,1) are strongly orthogonal, giving commuting root SL2's.
def norm(a,b):
    return 2*a*a-6*a*b+6*b*b
s, l = (1,1), (3,1)
assert (norm(*s), norm(*l)) == (2,6)
assert all(norm(s[0]+k*l[0],s[1]+k*l[1]) == 8 for k in (-1,1))
assert tuple(reversed((s[0],3*s[1]))) == l
print("G2 independent rank-one subsystem:",s,l,"sum/difference squared norms 8,8")

# Use actual unitary transvections, Suzuki matrices (also in the stable
# middle B2 Levi of 2F4), and the diagonal pair in the G2 root subsystem.
for typ,r,f,p,e in [("Sz",2,9,3,1), ("2F4/B2",2,7,7,1),
                    ("2G2/A1xA1",3,5,5,1), ("PSU3",3,5,5,2)]:
    q, q0, Q = r**f, r**(f//p), r**(e*f)
    order = {"Sz":q**2*(q*q+1)*(q-1),
             "2F4/B2":q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1),
             "2G2/A1xA1":q**3*(q**3+1)*(q-1),
             "PSU3":q**3*(q**3+1)*(q*q-1)//gcd(q+1,3)}[typ]
    assert gcd(p,order) == 1
    modulus,add,mul,pw = field(r,e*f)
    neg = lambda a: mul(r-1,a)
    w = pw(r,(Q-1)//(q-1))
    Kstar = [pw(w,k) for k in range(q-1)]
    assert len(set(Kstar)) == q-1
    N = 3 if e == 2 else 4
    def matrix(entries):
        return tuple(tuple(entries.get((i,j),int(i == j)) for j in range(N))
                     for i in range(N))
    def diag(*a):
        return matrix({(i,i):x for i,x in enumerate(a)})
    def M(a,b):
        def entry(i,j):
            x = 0
            for k in range(N):
                x = add(x,mul(a[i][k],b[k][j]))
            return x
        return tuple(tuple(entry(i,j) for j in range(N)) for i in range(N))
    def frob(a,n):
        return tuple(tuple(pw(x,n) for x in row) for row in a)
    if typ == "PSU3":
        v = pw(r,(Q-1)//(q0*q0-1))
        lam = add(v,neg(pw(v,q0)))
        assert lam and pw(lam,q) == neg(lam) and pw(lam,q0*q0) == lam
        def U(x):
            return matrix({(0,2):mul(lam,x)})
        def B(t):
            return diag(t,1,pw(t,-1))
        J = ((0,0,1),(0,1,0),(1,0,0))
        for a in (U(w),B(w)):
            adj = tuple(zip(*frob(a,q)))
            assert M(M(adj,J),a) == J
        E = 2
    else:
        theta = r**((f+1)//2)
        if typ == "2G2/A1xA1":
            def U(x):
                return matrix({(0,1):x,(2,3):pw(x,theta)})
            def B(t):
                return diag(t,pw(t,-1),pw(t,theta),pw(t,-theta))
            for a in (U(w),B(w)):
                top = tuple(row[:2] for row in a[:2])
                bot = tuple(row[2:] for row in a[2:])
                assert frob(top,theta) == bot and frob(bot,theta//r) == top
            E = 2
        else:
            def U(x):
                return matrix({(2,0):x,(3,1):x,(3,0):pw(x,theta)})
            def B(t):
                return diag(pw(t,-1-theta),pw(t,-1),t,pw(t,1+theta))
            E = 2+theta
    I = matrix({})
    scales = {}
    for h in Kstar:
        if pw(h,q0) == h:
            for t in Kstar:
                scales[mul(h,pw(t,E))] = (h,t)
    assert len(scales) == q-1
    print(typ,"q, q0, modulus, scale index:",q,q0,modulus,gcd(E,q-1))
    for j in range(1,p):
        n = q0**(e*j)
        F = lambda a: frob(a,n)
        z = w
        d = add(z,neg(pw(z,n)))
        assert d and M(U(z),F(U(neg(z)))) == U(d)
        h,t = scales[d]
        b,bi = B(t),B(pw(t,-1))
        assert F(U(h)) == U(h) and M(M(b,U(h)),bi) == U(d)
        def column(g,gi):
            assert M(g,gi) == I
            return M(g,F(gi)),M(F(g),gi)
        c,ci = column(bi,b)
        c2,c2i = column(M(bi,F(U(z))),M(F(U(neg(z))),b))
        assert M(ci,c2) == U(h) != I
        assert M(c,F(ci)) == M(c2,F(c2i))
        if j == 1:
            print("  first (z,d,h,t):", (z,d,h,t))
    print("  distinct-column matrix collisions for all",p-1,"field generators")
```

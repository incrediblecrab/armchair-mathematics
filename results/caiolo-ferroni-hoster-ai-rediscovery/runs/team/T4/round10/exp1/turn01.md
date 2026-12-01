```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial, lcm
from sympy import QQ, Poly, symbols
from sympy.polys.rings import ring

R, q = ring("q", QQ)
one, zero = R.one, R.zero
ambient = (0, 7, 0)  # radical dimension, nondegenerate rank, even-rank Witt sign
a = (1, 114, 720, 272)

@cache
def lines(d):
    return sum((q**i for i in range(d)), zero)

@cache
def hypers(A):
    e, m, s = A
    h = m // 2
    out = {}
    def add(B, c):
        if c:
            out[B] = c
    if e:
        add((e-1, m, s), lines(e)*q**m)
    if m % 2:
        if m >= 3:
            add((e+1, m-2, 0), lines(m-1))
        for sign in (1, -1):
            add((e, m-1, sign), (q**(2*h) + sign*q**h)*QQ(1, 2))
    elif m:
        add((e+1, m-2, s), lines(m-1) + s*q**(h-1))
        add((e, m-1, 0), q**(m-1) - s*q**(h-1))
    assert sum(out.values(), zero) == lines(e+m)
    return out

@cache
def below(A):
    # Descend through ALL vector subspaces, then select those spanned by singular points.
    layer = {A: one}
    d = sum(A[:2])
    good = []
    for i in range(d+1):
        for B, c in layer.items():
            e, m, s = B
            if m != 1 and not (m == 2 and s == -1):
                good.append((B, c))
        if i < d:
            nxt = defaultdict(lambda: zero)
            for B, c in layer.items():
                for C, t in hypers(B).items():
                    nxt[C] += c*t
            layer = {C: t.exquo(lines(i+1)) for C, t in nxt.items()}
    return tuple(good)

@cache
def flag(A, b, mask):
    if not mask:
        return one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    total = zero
    for B, count in below(A):
        j = r - sum(B[:2])
        if 0 <= j <= b:
            total += count * comb(b, j) * flag(B, j, rest)
    return total

def gamma(f):
    h = list(f)
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                h[mask] -= h[mask ^ (1 << i)]
    return [sum(h[63 ^ s] for s in range(32)
                if not (s & (s << 1)) and s.bit_count() == j) for j in range(4)]

# Independent flag change: seven old coatoms versus one new coatom.
loss = []
for mask in range(64):
    m, count, last = 7, 1, 0
    for r in range(5, 0, -1):
        if mask & (1 << (r-1)):
            if not last:
                last = r
            count *= comb(m, r)
            m = r
    loss.append((6-last)*count if mask & 32 else 0)
assert tuple(gamma(loss)) == a

rows = [gamma([flag(ambient, b, s) for s in range(64)]) for b in range(7)]
diff = []
while rows:
    diff.append(rows[0])
    rows = [[b-a0 for a0,b in zip(L,H)] for L,H in zip(rows, rows[1:])]

# Integer scaling for the ordinary monomial basis u=q-3, v=n-9.
den = lcm(*(int(c.denominator) for row in diff for p in row for c in p.values()))
scale = 5040*den
du = max(i for row in diff for p in row for (i,) in p)
U = 4*du+1
Z = 25*U
def falling(j):
    f = [1]
    for i in range(j):
        f = [(9-i)*x+y for x,y in zip(f+[0], [0]+f)]
    return f

G = [defaultdict(int) for _ in range(4)]
for j, row in enumerate(diff):
    for t, p in enumerate(row):
        for (i,), c in p.items():
            w = int(c.numerator)*(scale//(int(c.denominator)*factorial(j)))
            for h in range(i+1):
                b = w*comb(i,h)*3**(i-h)
                for v, f in enumerate(falling(j)):
                    G[t][h+U*v] += b*f

P = {U*v: f*(scale//5040) for v,f in enumerate(falling(6))}
def clean(p):
    return {i:c for i,c in p.items() if c}
def lin(p, A, r, B):
    out = {i:A*c for i,c in p.items()}
    for i,c in r.items():
        out[i] = out.get(i,0)+B*c
    return clean(out)
def mul(p,r):
    out = defaultdict(int)
    for i,c in p.items():
        for j,b in r.items():
            out[i+j] += c*b
    return clean(out)
F = []
for p, ai in zip(G,a):
    end = lin(p,1,P,-ai)
    F.append(clean(dict(p) | {i+Z:c for i,c in end.items()}))

def discr(f):
    A,B,C,D = f
    y = lin(mul(B,B),1,mul(A,C),-3)
    z = lin(mul(C,C),1,mul(B,D),-3)
    x = lin(mul(B,C),1,mul(A,D),-9)
    out = lin(mul(y,z),4,mul(x,x),-1)
    assert all(c % 3 == 0 for c in out.values())
    return {i:c//3 for i,c in out.items()}

def atq(p, qval):
    out = defaultdict(int)
    for i,c in p.items():
        out[i-i%U] += c*(qval-3)**(i%U)
    return clean(out)

def decoded(i):
    return (i%U, (i//U)%25, i//Z)

K = symbols("K")
def kquartic(qval,n):
    g = [sum(c*(n-9)**(i//U) for i,c in atq(p,qval).items())//scale for p in G]
    A,B,C,D = [x-K*y for x,y in zip(g,a)]
    return Poly(B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D,K)

print("q-degree of gamma, integer scale:",du,scale,flush=True)
for qval in (3,5,9,27,49,81,25):
    fq = [atq(p,qval) for p in F]
    d = discr(fq)
    print("q",qval,"positive D coefficients",sum(c>0 for c in d.values()),"/125",
          "min",Fraction(min(d.values()),scale**4),
          "k=P min",Fraction(min(d.get(4*Z+j*U,0) for j in range(25)),scale**4),
          "gamma endpoints strictly coefficient-positive",
          all(p.get(z*Z+j*U,0)>0 for p in fq for z in range(2) for j in range(7)),
          flush=True)
    if min(d.values()) < 0 or d.get(0,0)<=0 or d.get(4*Z,0)<=0:
        exceptional = []
        for n in range(9,161):
            pol = kquartic(qval,n)
            right = QQ(comb(n,6),7)
            roots = pol.count_roots(0,right)
            if roots or pol.eval(0)<=0:
                exceptional.append((n,int(roots),str(pol.intervals(inf=0,sup=right))))
        print("Sturm exceptions on packing interval:",exceptional,flush=True)

for n in (102,103):
    pol = kquartic(25,n)
    print("q=25 calibration n",n,"negative and nonnegative k-roots",
          pol.count_roots(-float("inf"),0),pol.count_roots(0,float("inf")),flush=True)

D = discr(F)
print("symbolic D degrees",tuple(max(decoded(i)[j] for i in D) for j in range(3)))
for z in range(5):
    part = {i:c for i,c in D.items() if i//Z==z}
    print("z",z,"terms",len(part),"negative",sum(c<0 for c in part.values()),
          "min nonzero",Fraction(min(part.values()),scale**4),
          "constant(u,v)",Fraction(part.get(z*Z,0),scale**4))
print("first negative monomials",[(decoded(i),Fraction(c,scale**4))
      for i,c in sorted(D.items()) if c<0][:6])
for j,p in enumerate(F):
    print("gamma",j,"endpoint term counts, negative counts, constants:",
          [(sum(i//Z==z for i in p),sum(i//Z==z and c<0 for i,c in p.items()),
            Fraction(p.get(z*Z,0),scale)) for z in (0,1)])
```

```python
from fractions import Fraction as F
from math import gcd, prod
import sympy as s
from sympy.matrices.normalforms import smith_normal_form

# Simple coroot basis: three outer nodes first, central node last.
I = s.ImmutableMatrix(s.eye(4))
cartan = s.Matrix([[2,0,0,-1], [0,2,0,-1], [0,0,2,-1], [-1,-1,-1,2]])
r = [s.ImmutableMatrix(I - I[:, i]*cartan[i, :]) for i in range(4)]
tau = I[:, [1,2,0,3]]
q = s.Symbol("q")

def group(gens):
    seen, todo = {I}, [I]
    while todo:
        a = todo.pop()
        for b in gens:
            c = a*b
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return seen

W, WL = group(r), group(r[:3])
E, B = r[3]*r[0]*tau, -r[0]*tau
A, L = q**3-1, (q-1)*(q**3+1)
N, M = q**4-q**2+1, A*(q+1)

def cp(b):
    return b.charpoly(q).as_expr()

def centralizer(b):
    return [w for w in W if w*b == b*w]

assert len(W) == 192 and len(WL) == 8 and -I in W
assert s.expand(cp(E)-N) == s.expand(cp(B)-M) == 0
for name, b in [("first", E), ("second", B)]:
    c = len(centralizer(b))
    print(name, "characteristic polynomial:", s.factor(cp(b)),
          "W-centralizer:", c, "weight:", F(1,c))
    assert c == 4

levi_types = {}
for w in WL:
    f = s.factor(cp(w*tau))
    levi_types[f] = levi_types.get(f, 0) + 1
print("Levi twisted Weyl elements by torus order:", levi_types)
assert levi_types == {s.factor((q-1)*A): 4, s.factor(L): 4}
assert all(s.expand(x) == 0 for x in (tau**3-I))
print("Split Levi exponent divides q^3-1 since tau^3=I.")

K = q*B-I
minors = [s.expand(K.extract([0,1,2], cols).det())
          for cols in ([0,1,2], [1,2,3])]
print("Second torus presentation:", K.tolist(), "3x3 minors:", minors)
assert {s.expand(m) for m in minors} == {A, -q}
print("Those minors are coprime at every integer q, so the second torus is cyclic.")

u, v = q*q+q+1, q*q-q+1
assert s.expand((q*q+1)*N-(q**6-1)) == 2  # N is odd
assert s.expand(M-(q*q-1)*u) == s.expand(L-(q*q-1)*v) == 0
assert s.resultant(u,v,q) == 4 and u.subs(q,-1) == 1
# u,v are odd: gcd(M,L)=q^2-1; gcd(A,q^2-1)=q-1.
outside = s.factor(M-A-(q*q-1)+(q-1))
assert s.cancel(outside/M-q*q/u) == 0
lower = (1-1/N+outside/M)/4
print("Second torus elements outside both Levi order tests:", outside)
print("Two-torus bound:", s.factor(lower), "limit:", s.limit(lower,q,s.oo))
print("Derivatives of the two unweighted fractions:",
      s.factor(s.diff(1-1/N,q)), s.factor(s.diff(q*q/u,q)))

def invariants(b, t):
    D = smith_normal_form(t*b-I, domain=s.ZZ)
    return [abs(int(D[i,i])) for i in range(4)]

for t in (2,3,4,5,7,8,9,16):
    a,l,n,m = [int(f.subs(q,t)) for f in (A,L,N,M)]
    assert gcd(n,t**12*(t**6-1)*(t-1)) == 1
    assert invariants(tau,t)[-1] == a and invariants(B,t)[-1] == m
    hits = gcd(m,a)+gcd(m,l)-gcd(m,gcd(a,l))
    bound = F(n-1,4*n)+F(m-hits,4*m)
    assert bound == F(s.cancel(lower.subs(q,t)))
    print("q =",t,"torus sizes =", (n,m), "excluded counts =", (n-1,m-hits),
          "subtotal =",bound)

# Independent ordinary-class certificate at q=2, without torus averaging.
order = 2**12*(2**8+2**4+1)*(2**6-1)*(2**2-1)
P = 2**12*(2**6-1)*(2-1)
assert order//P == 819
count = 0
for b in (E,B):
    k = 2*b-I
    n = abs(int(k.det()))
    adj = k.adjugate()
    gen = next(x for x in (adj[:,i] for i in range(4))
               if gcd(n,*map(int,x)) == 1)
    key = lambda z: tuple(int(x)%n for x in z)
    assert key(k*gen) == (0,0,0,0)
    assert sum(key(w*gen) == key(gen) for w in W) == 1
    # Trivial geometric Weyl stabilizer: the generator and all its
    # coprime powers have centralizer exactly this torus.
    points = {key(j*gen) for j in range(1,n) if gcd(j,n)==1}
    powers = len(points)
    cw = centralizer(b)
    classes = 0
    while points:
        z = s.Matrix(min(points))
        orbit = {key(w*z) for w in cw}
        assert len(orbit) == 4 and orbit <= points
        points -= orbit
        classes += 1
    assert (2**3-1)%n and ((2-1)*(2**3+1))%n
    count += classes*(order//n)
    print("q=2: element order, generators, classes, class size:",
          n, powers, classes, order//n)
print("Degree 819: certified derangements / group order:", count, "/", order,
      "=", F(count,order), "margin above 89/325:", F(count,order)-F(89,325))
```

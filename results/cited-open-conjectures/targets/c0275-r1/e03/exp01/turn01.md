```python
from functools import cache
from itertools import product
import sympy as s

# Homogenized forms, in order g,a,b,c,d,e: t,x,x-t,x-2t,y,y-t.
names = "gabcde"
forms = s.Matrix([(0,0,1), (1,0,0), (1,0,-1), (1,0,-2), (0,1,0), (0,1,-1)])
E, g, J = 63, 1, 2
z = s.symbols("z")

@cache
def rank(A):
    return forms.extract([i for i in range(6) if A >> i & 1], range(3)).rank()

def submasks(A):
    B = A
    while True:
        yield B
        if B == 0:
            break
        B = (B-1) & A

@cache
def chi(lo, hi):
    return s.expand(sum((-1)**B.bit_count() * z**(rank(hi)-rank(lo|B))
                        for B in submasks(hi & ~lo)))

def beta(lo, hi):
    r = rank(hi)-rank(lo)
    return (-1)**(r-1)*s.diff(chi(lo, hi), z).subs(z, 1) if r else 0

def topes(lo, hi):
    # Used only when lo is a full flat, hence the contraction is loopless.
    return (-1)**(rank(hi)-rank(lo))*chi(lo, hi).subs(z, -1)

def label(A):
    return "".join(names[i] for i in range(6) if A >> i & 1) or "empty"

flats = [A for A in range(64) if all(rank(A|1<<i)>rank(A)
                                     for i in range(6) if not A >> i & 1)]
aff = [A for A in flats if not A & g]
for A in aff:
    upper = [F for F in flats if F & g and A & F == A]
    rhs = sum(s.diff(chi(A,F), z).subs(z,1)*chi(F,E) for F in upper)
    assert s.expand(chi(A,E)-(z-1)*rhs) == 0
    assert topes(A,E) == 2*sum(beta(A,F)*topes(F,E) for F in upper)
    if A in (J, J|16):
        print("contract", label(A), "chi", s.factor(chi(A,E)), "beta", beta(A,E),
              "strata (full zero flat, local beta, direction topes)",
              [(label(F), beta(A,F), topes(F,E)) for F in upper])
print("Marked characteristic-polynomial identity checked for", len(aff), "affine flats")

def contracted(y,t):
    return tuple(int(s.sign(v)) for v in (t,-t,-2*t,y,y-t))

P = [contracted(y,1) for y in (-1,s.Rational(1,2),2)]
D = [contracted(y,0) for y in (-1,1)]
U = [p for p in P if any(all(v == 0 or v == w for v,w in zip(d,p)) for d in D)]
print("M/a feasible topes in order g,b,c,d,e:", P)
print("Infinity covectors (nonzero):", D, "bounded:", [p for p in P if p not in U])
assert (len(P),len(U),len(P)-len(U)) == (3,2,beta(J,E))

def V(T, weights):
    return s.Matrix([[s.prod(w for w,x,y in zip(weights,p,q) if x != y)
                      for q in T] for p in T])

def det(A):
    dm = A.to_DM()
    return dm.domain.to_sympy(dm.det())

# Parallel class {g,b,c} has a single separation weight u=b_g*b_b*b_c.
u,v,w = s.symbols("u v w")
T = [(p[0],p[3],p[4]) for p in P]
T += [tuple(-x for x in p) for p in T]
central_det = det(V(T,(u,v,w)))
expected = (1-u**2)**2*(1-v**2)**2*(1-w**2)**2*(1-(u*v*w)**2)
assert s.expand(central_det-expected) == 0
print("M/a central determinant:", s.factor(central_det))

# Independently extract the singleton exponent in the original five-line
# example. At zero weights except a, the matrix consists of singletons and
# 2-by-2 blocks: precisely the pairs differing only at a.
def interval(i,n):
    return tuple(1 if j<i else -1 for j in range(n))

grid = {(i,j):(1,)+interval(i,3)+interval(j,2) for i,j in product(range(4),range(3))}
feas = list(grid.values())
unbd = [p for (i,j),p in grid.items() if i in (0,3) or j in (0,2)]
central = feas + [tuple(-x for x in p) for p in feas]

def exponent(T):
    return sum((p[0],-p[1],*p[2:]) in T for p in T)//2

exps = tuple(map(exponent,(central,feas,unbd)))
assert exps == (6,3,2)
print("f_a exponents (central at b_g=0, affine, unbounded):", exps,
      "Jacobi difference:", exps[2]-exps[1])
```

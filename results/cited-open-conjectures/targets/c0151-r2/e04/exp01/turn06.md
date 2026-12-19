```python
import itertools
import sympy as S

# Certify the single-edge test and an edge-averaged Gram for every t,
# not just sampled t, on K_3 x K_t. Vertices (r,c) are adjacent iff
# both coordinates differ. All edges are equivalent by symmetry.
t, h, x = S.symbols("t h x")
n, degree = 3*t, 2*(t-1)
twom = n*degree
target = 4*t**2
need = twom-target
types = list(itertools.product(range(3),range(3)))  # col type 2 means all columns >=2
def mass(c):
    return t-2 if c==2 else 1
def adjfixed(a,b):
    # b has a specified column 0 or 1
    return int(a[0]!=b[0] and a[1]!=b[1])
def ordered_adj_pairs(a,b):
    if a[0]==b[0]:
        return 0
    if a[1]==b[1]:
        return (t-2)*(t-3) if a[1]==2 else 0
    return mass(a[1])*mass(b[1])
def pattern(a,root1,root2):
    return 2*adjfixed(a,root1)+adjfixed(a,root2)

q = [pattern(a,(0,0),(1,1)) for a in types]
sizes = S.Matrix([sum(mass(a[1]) for a,c in zip(types,q) if c==k) for k in range(4)])
T = S.zeros(4)
for i,a in enumerate(types):
    for j,b in enumerate(types):
        T[q[i],q[j]] += ordered_adj_pairs(a,b)
T = T.applyfunc(S.factor)
R = S.diag(*[1/z for z in sizes])*T  # similar to normalized compression
assert (R*S.ones(4,1)-degree*S.ones(4,1)).applyfunc(S.simplify)==S.zeros(4,1)
print("class sizes:",list(sizes),"ordered class edge counts:",T.tolist())
print("quotient charpoly:",S.factor(R.charpoly(x).as_expr()))

# Removing just the known positive Perron root gives an exact upper
# bound on captured negative energy. Strictly below 'need' proves failure.
upper = S.factor(S.trace(R*R)-degree**2)
single_gap = S.factor(need-upper)
print("required capture:",S.factor(need),"upper bound:",upper,"need-upper:",single_gap)

def positive_tail(expr,start):
    num,den = S.fraction(S.factor(expr))
    pols = [S.Poly(v.subs(t,h+start),h) for v in (num,den)]
    if pols[1].LC()<0:
        pols=[-p for p in pols]
    return all(p.nth(0)>0 and all(c>=0 for c in p.all_coeffs()) for p in pols)

cutoff = next((k for k in range(4,150) if positive_tail(single_gap,k)),None)
print("single edge certified insufficient for ALL t >=",cutoff)
for k in range(4,cutoff or 18):
    poly=R.subs(t,k).charpoly(x).as_poly()
    lo=hi=S.Integer(0)
    for (a,b),mult in poly.intervals(eps=S.Rational(1,10**18)):
        if a<0:
            lo+=mult*min(0,b)**2
            hi+=mult*a**2
    req=need.subs(t,k)
    status="pass" if lo>=req else "fail" if hi<req else "undecided"
    print("single edge t",k,status,"capture times 10^9 enclosed by",
          S.floor(10**9*lo),S.ceiling(10**9*hi),"required",req)

# Compute the actual averaged witness, not the average of squared norms.
# Each (x,y) belongs to one of four orbits, according to which coordinates
# agree. Ordered root edges have the exact multiplicities counted above.
simplex = S.zeros(4)
simplex[1:,1:] = 3*S.eye(3)-S.ones(3)
a0=(0,0)
sq=0
for r,c in itertools.product(range(2),repeat=2):
    b0=(r,c)
    total=0
    for a,b in itertools.product(types,repeat=2):
        wt=ordered_adj_pairs(a,b)
        qa=2*adjfixed(a,a0)+adjfixed(b,a0)
        qb=2*adjfixed(a,b0)+adjfixed(b,b0)
        total+=wt*simplex[qa,qb]
    entry=S.factor(total/(3*twom))
    count=n*(2 if r else 1)*((t-1) if c else 1)
    sq+=count*(r*c+entry)**2
    print("different row/col:",r,c,"Y entry:",entry,"multiplicity:",count)
sq=S.factor(sq)
gap=S.factor(target-sq)
print("edge-averaged norm squared:",sq,"target minus norm squared:",gap)
print("shared certificate strictly passes for ALL dense t>=4:",positive_tail(gap,4))
print("shifted numerator/denominator coefficients at t=4:",
      [S.Poly(v.subs(t,h+4),h).all_coeffs() for v in S.fraction(gap)])

# Independent spectral check from (J_3-I_3) tensor (J_t-I_t).
# A triangle uses three distinct rows and columns; no clique uses a row twice.
spec=[(2*(t-1),1),(1,2*(t-1)),(-(t-1),2),(-2,t-1)]
splus=S.expand(sum(l*l*m for l,m in spec[:2]))
assert S.expand(sum(l*l*m for l,m in spec)-twom)==0
print("omega=3; eigenvalue/multiplicity:",spec,"s+:",splus,
      "exact conjecture slack:",S.factor(target-splus))
```

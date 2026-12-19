```python
from math import comb
from fractions import Fraction

def profile(m, a, t):
    if not t:
        return 0
    h = [b*(t+1-b) for b in range(1,t+1)]
    for _ in range(m-2):
        right = sum((t+1-b)*v for b,v in enumerate(h,1))
        left = 0
        nxt = []
        for b,v in enumerate(h,1):
            left += b*v
            right -= (t+1-b)*v
            nxt.append((t+1-b)*left + b*right)
        h = nxt
    return sum(comb(t-b+a+1,a+1)*v for b,v in enumerate(h,1))

def cell_counts(m,a,tmax):
    lam = (2*m-1+a,)+tuple(range(2*m-3,0,-2))
    mu = tuple(range(2*m-4,0,-2))
    P = [(r,c) for r,v in enumerate(lam)
         for c in range(r+(mu[r] if r<len(mu) else 0),r+v)]
    pred = [sum(1<<j for j,q in enumerate(P) if q in ((r-1,c),(r,c-1)))
            for r,c in P]
    ideals = {0}
    sweeps = []
    for i,needed in enumerate(pred):
        edges = [(s,s|(1<<i)) for s in ideals if s&needed==needed]
        sweeps.append(edges)
        ideals.update(v for _,v in edges)
    v = dict.fromkeys(ideals,0)
    v[0] = 1
    full = (1<<len(P))-1
    out = [v[full]]
    for t in range(1,tmax+1):
        for edges in sweeps:
            for s,e in edges:
                v[e] += v[s]
        out.append(v[full])
    return out

# Check the row transfer against the literal cells of the extended shape.
for m in range(2,7):
    for a in (0,1,4,9):
        assert cell_counts(m,a,8)==[profile(m,a,t) for t in range(9)]

# Exact differences of the counts give c_j, hence [t]F=sum (-1)^(j-1)c_j/j.
count = 0
for m in range(2,25):
    for a in (0,1,2,5,11,30):
        N = 3*m-2+a
        v = [profile(m,a,t) for t in range(N+2)]
        L = Fraction(0)
        for j in range(1,N+2):
            v = [v[i+1]-v[i] for i in range(len(v)-1)]
            if j<=N:
                assert v[0]>0
                L += Fraction((-1)**(j-1)*v[0],j)
            else:
                assert v==[0]
        expected = Fraction(2,m*comb(a+2*m,m))
        assert L==expected,(m,a,L,expected)
        count += 1
        if (m,a) in ((2,30),(10,11),(24,30)):
            print("m,a,N,L:",m,a,N,L,flush=True)
print("literal-cell cross-checks:",5*4,"parameter pairs certified by differences:",count)

# Algebraic check for the general-parameter derivation. H_{bc} is (t+1)
# times the inverse Dirichlet second difference, and H*1=(t+1)*b*(t+1-b)/2.
# At t=0, H^k*1 specializes to q_k(b)=(-1)^k binom(b+k-1,2k).
# Pascal twice gives -Delta^2 q_k=q_{k-1}, with q_k(0)=q_k(1)=0.
from sympy import Dummy, Poly, Rational, prod
b = Dummy('b')
q = Poly(1,b)
for k in range(1,33):
    p = Poly((-1)**k*prod((b+k-1-i)*Rational(1,i+1) for i in range(2*k)),b)
    assert 2*p-p.shift(-1)-p.shift(1)==q
    assert p.eval(0)==p.eval(1)==0
    q = p
print("Dirichlet polynomial identity checked through k=32")
```

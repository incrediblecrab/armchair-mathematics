```python
from itertools import combinations
from math import prod
import sympy as sp

# Seek a single tail certificate valid at every span, including spans not
# enumerated. Set x = offset from the first cut, L = W-1, n = N+1,
# c = (N-2A-1)/2. Reflection sends c to L-c, so take 2c >= L.
x, h, c, n, L = sp.symbols("x h c n L", real=True)
B = n/2

def T(f):
    # Sign of the increment of C(N,A+x)*f(x): the omitted multiplier
    # C(N,A+x)/(A+x+1) is strictly positive on 0 <= x <= L.
    fp = f.subs(x, x+1)
    return B*(fp-f) - (x-c)*(fp+f)

def identical(a, b):
    assert sp.Poly(a-b, x, h, c, n, L).is_zero

# All gaps even, or odd gap separating two odd-length blocks:
# the cubic makes the six weighted values nonnegative and strictly increasing.
f3 = x*(x+1)*(x+2)
bracket = 3*n - 2*(2*x+3)*(x-c)
identical(2*T(f3), (x+1)*(x+2)*bracket)
positive = (3*(n-L**2) + L*(L-3) + (L-x)*(2*L+2*x+3)
            + (2*x+3)*((2*c-L)+(L-x)))
identical(bracket, positive)
print("Cubic increment certificate verified: strictly positive for n>=L^2,"
      " L>=8, 0<=x<=L, 2c>=L.")

# Odd gap separating two even-length blocks: take h to be the last node
# of the first block. The linear test decreases on that block and increases
# on the second. Its sign at individual nodes need not be controlled.
f1 = 2*(c-h)*(x-h) - (B+c-h)
square = n - (x-h)**2 + (2*(c-h)-(x-h))**2
identical(T(f1), (x-h)*square)
print("Linear increment certificate verified: sign(x-h) for n>=L^2,"
      " 0<h<L and 0<=x<=L, since |x-h|<L.")

# Verify the sign of the test pairing from its initial value and five
# successive increments. m = length of first block, or 6 for no odd gap.
for m in range(1, 7):
    eps = [(-1)**(i + (i >= m)) for i in range(6)]
    total = sum(eps)
    tail = [sum(eps[i+1:]) for i in range(5)]
    if m == 6:
        assert total == 0 and max(tail) <= 0 and min(tail) < 0
    elif m % 2:
        assert total >= 0 and min(tail) >= 0 and max(tail) > 0
    else:
        assert total == tail[m-1] == 0
        assert max(tail[:m-1]) <= 0 and min(tail[:m-1]) < 0
        assert min(tail[m:]) >= 0 and max(tail[m:]) > 0
    print("first block", m, "initial coefficient", total, "increments", tail)

# Check the actual integer binomial pairings at and beyond the cutoff,
# independently of the symbolic increment calculations.
placements = 0
for W in range(9, 19):
    l = W-1
    patterns = []
    for middle in combinations(range(1, W), 4):
        s = (0,) + middle + (W,)
        odds = [i+1 for i in range(5) if (s[i+1]-s[i]) % 2]
        if len(odds) > 1:
            continue
        m = odds[0] if odds else 6
        eps = tuple((-1)**(i+t) for i,t in enumerate(s))
        patterns.append((s, eps, m))
    for dim in (l*l, l*l+1, 2*l*l+3):
        N = dim-1
        row = [1]
        for k in range(N):
            row.append(row[-1]*(N-k)//(k+1))
        for a in range((N-W)//2 + 1):
            c2 = N-2*a-1
            assert c2 >= l
            for s,eps,m in patterns:
                if m in (2,4):
                    hh = s[m-1]
                    f = [(c2-2*hh)*(t-hh) - (N-a-hh) for t in s]
                else:
                    f = [t*(t+1)*(t+2) for t in s]
                pairing = sum(e*row[a+t]*v for e,t,v in zip(eps,s,f))
                assert pairing < 0 if m == 6 else pairing > 0
                placements += 1
print("Direct integer cut pairings checked:", placements)
print("Uniform necessary condition for a six-cut hit: n < (W-1)^2.")

# Independently redo the only exceptional class through W=184, using the
# uniform cutoff instead of any interval boxes or precomputed CRT lists.
s = (0,4,122,140,148,176)
J = [(-1)**t * abs(prod(t-k for k in s if k != t)) for t in s]
def roots(p):
    rows = []
    for i,(l,r) in enumerate(zip(s,s[1:])):
        d = [J[i]*prod((a+k+1) for k in range(l,r)) % p for a in range(p)]
        h0 = [J[i+1]*prod((b-k) for k in range(l,r)) % p for b in range(p)]
        rows.append((l,r,d,h0))
    out = []
    for a in range(p):
        for b in range(p):
            u = v = 0
            for l,r,d,h0 in rows:
                X,Y = (d[a]-h0[b])%p, (r*d[a]-l*h0[b])%p
                if (u*Y-v*X)%p:
                    break
                if not (u or v):
                    u,v = X,Y
            else:
                out.append((a,b))
    return out

p,q = 179,181
rp,rq = roots(p),roots(q)
assert len(rp) == len(rq) == 1
ab = tuple(v+p*((w-v)*pow(p,-1,q)%q) for v,w in zip(rp[0],rq[0]))
print("Exceptional pattern: residues", rp, rq, "least CRT margins", ab,
      "minimum n", 1+sum(ab), "versus strict upper bound", (s[-1]-1)**2)
assert 1+sum(ab) >= (s[-1]-1)**2
```

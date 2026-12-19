```python
from math import comb
from fractions import Fraction

def profile(m, a, t):
    if t == 0:
        return 0
    h = [b*(t+1-b) for b in range(1, t+1)]
    for _ in range(m-2):
        right = sum((t+1-b)*v for b,v in enumerate(h, 1))
        left = 0
        nxt = []
        for b,v in enumerate(h, 1):
            left += b*v
            right -= (t+1-b)*v
            nxt.append((t+1-b)*left + b*right)
        h = nxt
    return sum(comb(t-b+a+1, a+1)*v for b,v in enumerate(h, 1))

def cell_counts(m, a, tmax):
    lam = (2*m-1+a,) + tuple(range(2*m-3, 0, -2))
    mu = tuple(range(2*m-4, 0, -2))
    cells = [(r,c) for r,v in enumerate(lam)
             for c in range(r+(mu[r] if r<len(mu) else 0), r+v)]
    ix = {p:i for i,p in enumerate(cells)}
    pred = [sum(1 << ix[q] for q in ((r-1,c),(r,c-1)) if q in ix)
            for r,c in cells]
    ideals = {0}
    for i,needed in enumerate(pred):
        bit = 1 << i
        ideals.update([s|bit for s in ideals if s&needed == needed])
    # The zeta sweep can start at ANY ideal, including one that
    # already contains cells later than i in row-major order.
    sweeps = []
    for i,needed in enumerate(pred):
        bit = 1 << i
        sweeps.append([(s,s|bit) for s in ideals
                       if not s&bit and s&needed == needed])
    v = dict.fromkeys(ideals, 0)
    v[0] = 1
    full = (1 << len(cells))-1
    out = [v[full]]
    for _ in range(tmax):
        for edges in sweeps:
            for s,e in edges:
                v[e] += v[s]
        out.append(v[full])
    return out

pairs = 0
for m in range(2,7):
    for a in (0,1,4,9):
        got = cell_counts(m,a,8)
        want = [profile(m,a,t) for t in range(9)]
        assert got == want, (m,a,got,want)
        pairs += 1
print("literal-cell agreement at t=0..8 for",pairs,"bases/extension pairs",flush=True)

pairs = 0
for m in range(2,25):
    for a in (0,1,2,5,11,30):
        N = 3*m-2+a
        v = [profile(m,a,t) for t in range(N+2)]
        L = Fraction(0)
        for j in range(1,N+2):
            v = [y-x for x,y in zip(v,v[1:])]
            if j <= N:
                assert v[0] > 0
                L += Fraction((-1)**(j-1)*v[0],j)
            else:
                assert v == [0]
        expected = Fraction(2,m*comb(a+2*m,m))
        assert L == expected, (m,a,L,expected)
        pairs += 1
        if (m,a) in ((2,30),(10,11),(24,30)):
            print("m,a,N,L:",m,a,N,L,flush=True)
print("exact strict-chain sums agreeing with 2/(m*binom(a+2m,m)):",pairs,flush=True)

# At t=0, (H^(m-1)1)(b) specializes to
# (-1)^k binom(b+k-1,2k), k=m-1, by the Dirichlet second difference.
# Put s=b-1, n=a+1. For ell(f)=[t] sum_{s=0}^{t-1} f(s),
# ell(binom(s,n)binom(s,j))=(-1)^(n+j) Beta(n+1,j+1).
# Vandermonde on binom(s+k,2k) leaves a beta integral with integrand
# x^n sum_j (-1)^(k+j) binom(k,2k-j)(1-x)^j = x^(n+k)(1-x)^k.
for k in range(1,33):
    for n in (1,2,5,12,31):
        beta_sum = sum(Fraction((-1)**(k+j)*comb(k,2*k-j),
                                (n+j+1)*comb(n+j,j))
                       for j in range(k,2*k+1))
        assert 2*beta_sum == Fraction(2,(k+1)*comb(n+2*k+1,k+1))
print("specialized beta-sum checks:",32*5)
```

```python
from itertools import accumulate
from operator import sub
from math import comb, factorial
from fractions import Fraction
from time import monotonic

# Push the number of reversals beyond the exhaustive 400-cell search.
ns = list(range(100, 351, 25))
start = monotonic()

def cells(f, n):
    if f == "A":
        mu = list(range(2*n, 0, -2))
        lam = [2*n+2, 2*n+1] + mu
    else:
        lam = list(range(2*n+3, 0, -2))
        mu = list(range(2*n-1, 0, -2))
    return {(i, i+d) for i, L in enumerate(lam)
            for d in range(mu[i] if i < len(mu) else 0, L)}

def degree(f, n):
    return 4*n + (3 if f == "A" else 4)

for n in [1, 2] + ns:
    for f in ("A", "B"):
        S = cells(f, n)
        lo = {i+j for i,j in S if (i-1,j) not in S and (i,j-1) not in S}
        hi = {i+j for i,j in S if (i+1,j) not in S and (i,j+1) not in S}
        assert len(S) == degree(f,n) and len(lo) == len(hi) == 1
        assert hi.pop() - lo.pop() == 3

def K(v):
    # K[p,q] = min(p+1,q+1). K is H^T H, and is H H^T with indices reversed.
    return list(accumulate(reversed(list(accumulate(reversed(v))))))

def minors(u,v):
    a = b = ans = 0
    for x,y in zip(u,v):
        ans += a*y-b*x
        a += x
        b += y
    return ans

want = set([1, 2] + ns)
data = {(f,n): [] for f in ("A","B") for n in want}
for t in range(2*max(ns)+4):
    u, v = [1]*(t+1), list(range(t+1))
    w = K(u)
    for n in range(1,max(ns)+1):
        u, v = w, K(v)
        w = K(u)
        if n in want and t <= 2*n+3:
            data["A",n].append(minors(u,v))
            # binom(t+1-p,2) = binom(t+2,2) - (K 1)[p].
            data["B",n].append(minors(u,w))
    if t and t % 175 == 0:
        print("positive nodes through",t,"seconds",round(monotonic()-start,1),flush=True)

def interpolate(values, D):
    # All maximal chains have four cells, so subtracting rank 0..3
    # identifies strict maps to [t] with weak maps to [t-3].
    # Order-polynomial reciprocity gives P(-t-3) = (-1)^D P(t).
    T = len(values)-1
    sign = (-1)**D
    vals = [sign*y for y in reversed(values)] + [0,0] + values
    left = -T-3
    diff = []
    for k in range(D+1):
        diff.append(vals[0])
        vals = list(map(sub,vals[1:],vals))
    assert vals and not any(vals) and diff[-1] > 0
    num = [diff[-1]]
    scale = 1
    for k in range(D-1,-1,-1):
        scale *= k+1
        root = left+k
        num = [scale*diff[k]-root*num[0]] + [
            a-root*b for a,b in zip(num,num[1:])] + [num[-1]]
    assert scale == factorial(D) and num[0] == 0 and sum(num) == scale
    return num,scale

total = shapes = zeros = negatives = 0
linear = {}
for n in [1,2] + ns:
    for f in ("A","B"):
        D = degree(f,n)
        c,den = interpolate(data[f,n],D)
        linear[f,n] = Fraction(c[1],den)
        if f == "B":
            assert linear[f,n] == Fraction(1,(2*n+3)*comb(2*n+2,n+1))
        if n == 1:
            assert linear[f,n] == (Fraction(9,140) if f=="A" else Fraction(1,30))
        if n not in ns:
            continue
        total += D
        shapes += 1
        zeros += c[1:].count(0)
        bad = [j for j in range(1,D+1) if c[j]<0]
        if bad:
            print("NEGATIVE",f,n,D,bad[0],Fraction(c[bad[0]],den),flush=True)
        negatives += len(bad)
    if n in (100,200,350):
        ratio = linear["A",n]/linear["B",n]
        print("n, degrees A/B, floor(10^8 * linear_A/linear_B):",
              n,degree("A",n),degree("B",n),10**8*ratio.numerator//ratio.denominator,flush=True)
print("new shapes, positive-degree coefficients, zeros, negatives:",shapes,total,zeros,negatives)
print("strictly decreasing linear coefficients on sampled n:",
      all(linear[f,a] > linear[f,b] for f in ("A","B") for a,b in zip(ns,ns[1:])))
print("elapsed seconds",round(monotonic()-start,1))
```

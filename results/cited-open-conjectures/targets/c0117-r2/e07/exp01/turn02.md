```python
from math import factorial
from pathlib import Path
from tempfile import mkdtemp
import pickle, time

work = Path(mkdtemp(prefix="lis-branch-"))
start = time.monotonic()
K = 24

# For z=x^2, set I_0(2x)=1 and x I_1(2x)=y formally.
# H_k=z^floor(k^2/4) det(I_{i-j}) is polynomial in (z,y),
# of degrees at most floor(k^2/4), k respectively:
# max_pi sum_i |i-pi(i)| = 2 floor(k^2/4).
def values(x, y):
    z = x*x
    S = [1, y]
    for j in range(2, K):
        S.append(z*S[-2] - (j-1)*S[-1])
    # S_j=x^j I_j. Scale every Toeplitz entry by x^(K-1).
    prev = [s*x**(K-1-j) for j,s in enumerate(S)]
    old = [1]*K
    ans = [1, 1]
    for k in range(2, K+1):
        curr = []
        for j in range(K-k+1):
            if not old[j]:
                return None
            num = prev[j]**2 - prev[abs(j-1)]*prev[j+1]
            curr.append(num//old[j])
        old, prev = prev, curr
        ans.append(curr[0]//x**((K-1)*k-2*(k*k//4)))
    return ans

def interp(xs, vals):
    # Integer monomial coefficients, via exact Newton divided differences.
    a = list(vals)
    for i in range(1,len(a)):
        for j in range(len(a)-1,i-1,-1):
            a[j], rem = divmod(a[j]-a[j-1],xs[j]-xs[j-i])
            assert rem == 0
    p = [a[-1]]
    for j in range(len(a)-2,-1,-1):
        p = [a[j]-xs[j]*p[0]] + [
            p[i-1]-xs[j]*p[i] for i in range(1,len(p))
        ] + [p[-1]]
    return p

samples = [[] for _ in range(K+1)]
zs = []
for x in range(1, K*K//4+2):
    zs.append(x*x)
    ys, rows = [], []
    y = 1001
    while len(ys) <= K:
        r = values(x,y)
        if r is not None:
            ys.append(y)
            rows.append(r)
        y += 1
    for k in range(1,K+1):
        if len(samples[k]) <= k*k//4:
            samples[k].append(interp(ys[:k+1], [r[k] for r in rows[:k+1]]))

# coeff[k][j][h] multiplies z^(-j) I_0^(k-h) (x I_1)^h
# in the unscaled Gessel determinant.
coeff = [None]
for k in range(1,K+1):
    by_h = [interp(zs[:len(samples[k])], col)[::-1] for col in zip(*samples[k])]
    coeff.append(list(zip(*by_h)))
for x,y in [(147,-13),(151,719)]:
    vv = values(x,y)
    assert vv is not None
    for k in range(1,K+1):
        J = k*k//4
        assert vv[k] == sum((x*x)**(J-j)*sum(c*y**h for h,c in enumerate(row))
                            for j,row in enumerate(coeff[k]))
with (work/"coeff.pkl").open("wb") as f:
    pickle.dump(coeff,f)
print("work directory:",work)
print("H1, H2, H3 in descending z powers:",coeff[1:4])
print("k, nonzero entries, maximum coefficient bits:",
      [(k,sum(bool(c) for r in coeff[k] for c in r),
        max(abs(c).bit_length() for r in coeff[k] for c in r))
       for k in (3,8,12,16,20,24)])
print("seconds:",round(time.monotonic()-start,2))
```

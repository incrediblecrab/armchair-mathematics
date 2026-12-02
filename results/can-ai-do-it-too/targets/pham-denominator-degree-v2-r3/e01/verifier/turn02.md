```python
from functools import cache
import sympy as sp

S, T = "WBB", "WWBB"
P = (S+T)*2 + (T+S)*2
p = len(P)
rot = {P[i:]+P[:i] for i in range(p)}
assert len(rot) == p
L = 3*p  # enough coefficients for numerator <= 2p, denominator <= p
m = (L+2)*p
K = 2*L+3

# r is an original row size. After t reverse moves it has size r+t
# if still present. h is the current partition length minus 1 minus t.
# A move requires r >= h; its result has length r+t, so new h = r-2.
@cache
def walks(rows, h):
    if not rows or rows[0] < h:
        return (1,)
    for j in range(1, len(rows)):
        if rows[j-1] - rows[j] > 2:
            # Across this gap all moves on smaller rows must come first.
            # If any smaller row is initially legal, all larger ones are
            # legal both initially and immediately after any smaller move.
            a, b = walks(rows[:j], h), walks(rows[j:], h)
            c = [0]*(len(a)+len(b)-1)
            for i, v in enumerate(a):
                for k, u in enumerate(b):
                    c[i+k] += v*u
            return tuple(c)
    ans = [1]
    for j, r in enumerate(rows):
        if r < h:
            break
        if j and rows[j-1] == r:
            continue
        a = walks(rows[:j]+rows[j+1:], r-2)
        ans.extend([0]*max(0, 1+len(a)-len(ans)))
        for k, u in enumerate(a, 1):
            ans[k] += u
    return tuple(ans)

g = [0]*(L+1)
for w in sorted(rot):
    rows = tuple(m-j+int(w[(j-1)%p]=="B") for j in range(1,K+1))
    length = m-1+int(w[-1]=="B")
    a = walks(rows, length-1)
    for k, v in enumerate(a[:L+1]):
        g[k] += v
    walks.cache_clear()
# Paths starting with a cycle edge contribute a shifted copy of all paths.
H = [g[0]] + [g[i]-g[i-1] for i in range(1,L+1)]
print("P, period, first levels:", P, len(rot), H[:12])

# Reconstruct with Theorem 1.2's bounds only; no proposed factors or
# numerator coefficients enter this calculation.
ns = range(2*p+1,L+1)
M = sp.Matrix([[H[n-j] for j in range(1,p+1)] + [-H[n]] for n in ns])
E, piv = M.rref()
assert p not in piv
q = [sp.Integer(1)] + [sp.Integer(0)]*p
for i,j in enumerate(piv):
    q[j+1] = E[i,-1]  # choose zero for all free variables
b = [sum(q[j]*H[n-j] for j in range(min(n,p)+1)) for n in range(L+1)]
assert not any(b[2*p+1:])
x = sp.Symbol("x")
def poly(a):
    return sp.Poly.from_list(list(reversed(a)), x, domain=sp.QQ)
R, Q = poly(b[:2*p+1]), poly(q)
C = R.gcd(Q)
R, Q = R.exquo(C), Q.exquo(C)
z = Q.nth(0)
R, Q = R.mul_ground(1/z), Q.mul_ground(1/z)
print("matched through degree:", L, "rank:", len(piv))
print("Q factorization:", sp.factor(Q.as_expr()))
print("R ascending:", [R.nth(i) for i in range(R.degree()+1)])
print("degrees and gcd:", R.degree(), Q.degree(), R.gcd(Q).as_expr())
```

```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial, lcm, prod

G, n, p = 23, 5, 5
q = 2*G//(p-1)
seed = (28, 22, 12, 7, 2)
delta = (4, 3, 2, 1, 0)
fac = [factorial(i) for i in range(80)]
odd = [prod(range(1, 2*i+2, 2)) for i in range(72)]

def parts(total, k, cap):
    if k == 1:
        if total <= cap:
            yield (total,)
        return
    for a in range(min(total, cap), (total+k-1)//k-1, -1):
        for rest in parts(total-a, k-1, a):
            yield (a,) + rest

def W(t):
    return prod(odd[a] for a in t)

def norm(t):
    # W_lambda times the normalization (1-14), independent of lambda.
    return prod(2*j-2*i+1 for i, a in enumerate(t) for j in range(1, a+1))

def sign(s):
    return (-1)**sum(a > b for i, a in enumerate(s) for b in s[i+1:])

perms = [(s, sign(s)) for s in permutations(range(n))]
shifts = [(tuple(delta[j]-delta[s[j]] for j in range(n)), e) for s, e in perms]

def alternant_term(t, shift):
    a = tuple(x+y for x, y in zip(t, shift))
    return None if min(a) < 0 else tuple(sorted(a, reverse=True))

# Recover the small P_{r,5} from complete low-genus integrals, avoiding
# ambiguities in the transcription of Table 1. DVV sums over labelled subsets.
def psi(t):
    return dvv(tuple(sorted(t)))

@cache
def dvv(t):
    m = len(t)
    h, rem = divmod(sum(t)-m+3, 3)
    if rem or h < 0 or 2*h-2+m <= 0:
        return F(0)
    if h == 0:
        return F(fac[m-3], prod(fac[x] for x in t))
    if m == 1:
        return F(1, 24**h * fac[h])
    d, rest = t[0], t[1:]
    if d == 0:
        return sum(psi(rest[:i]+(x-1,)+rest[i+1:])
                   for i, x in enumerate(rest) if x)
    if d == 1:
        return (2*h+m-3)*dvv(rest)
    join = sum((odd[d+x-1]//odd[x-1]) * psi(rest[:i]+(d+x-1,)+rest[i+1:])
               for i, x in enumerate(rest))
    split = F(0)
    for a in range(d-1):
        b = d-2-a
        term = psi((a,b)+rest)
        for mask in range(1 << len(rest)):
            left = (a,)+tuple(x for j,x in enumerate(rest) if mask >> j & 1)
            u = psi(left)
            if u:
                right = (b,)+tuple(x for j,x in enumerate(rest) if not (mask >> j & 1))
                term += u*psi(right)
        split += odd[a]*odd[b]*term
    return (join + split/2)/odd[d]

# Batched Leibniz expansion of (3-27). Column j is multiplied by
# floor(L_j(mu)/3)!; the resulting nonzero entries are falling factorials.
fall = [[fac[t]//fac[t-u] if u <= t else 0 for u in range(26)] for t in range(26)]

def compile_Q(coeff):
    den = lcm(*(x.denominator for x in coeff.values()))
    groups = defaultdict(list)
    for nu, x in coeff.items():
        L = tuple(a+d for a,d in zip(nu, delta))
        w = int(den*x)
        for s,e in perms:
            groups[tuple(L[i]%3 for i in s)].append(
                (tuple(L[i]//3 for i in s), e*w))
    def evaluate(mu):
        L = tuple(a+d for a,d in zip(mu, delta))
        t = tuple(v//3 for v in L)
        rows = [fall[v] for v in t]
        acc = sum(w*prod(row[i] for row,i in zip(rows,u))
                  for u,w in groups.get(tuple(v%3 for v in L), ()))
        return F(acc, den*prod(fac[v] for v in t))
    return evaluate

weighted_D = {}  # stores 12^r D_{r,5}(nu)
support = []
for r in range(7):
    shapes = list(parts(3*r+2, n, 3*r+2))
    mon = {t: W(t)*psi(t) for t in shapes}
    old_Q = compile_Q(weighted_D)
    new = {}
    for mu in shapes:
        schur = sum(e*mon.get(alternant_term(mu, s), 0) for s,e in shifts)
        w = F(24**r * schur, norm(mu)) - old_Q(mu)
        if w:
            new[mu] = w
    weighted_D.update(new)
    support.append(len(new))
print("nonzero D by r:", support, flush=True)

shapes = list(parts(3*G+2, n, 3*G+2))
Qsum = compile_Q(weighted_D)
B = {mu: F(norm(mu), 24**G)*Qsum(mu) for mu in shapes}
den = lcm(*(b.denominator for b in B.values()))

# Compute every complete Kostka sum over the integers with one common
# denominator. Multiplication by the Vandermonde gives a unitriangular
# system: at exponent lambda+delta the identity permutation contributes
# c_lambda, and every other valid term has a lexicographically larger index.
c = {}
for t in shapes:
    v = int(den*B[t])
    for s,e in shifts[1:]:
        u = alternant_term(t, s)
        if u is not None:
            v -= e*c[u]
    c[t] = v

def integral(t):
    return F(c[t], den*W(t))

def v5(x):
    assert x
    x = abs(x)
    k = 0
    while x%5 == 0:
        k += 1
        x //= 5
    return k

def unit25(f):
    a,b = f.as_integer_ratio()
    return (a//5**v5(a))*pow(b//5**v5(b), -1, 25)%25

I = integral(seed)
assert integral((71,0,0,0,0)) == F(1, 24**G*fac[G])
assert integral((70,1,0,0,0)) == 48*F(1, 24**G*fac[G])
print("seed:", seed, "I =", I, "v5(I) =", v5(I.numerator)-v5(I.denominator),
      "unit mod 25 =", unit25(I), "h =", v5(W(seed))-q, flush=True)

# Independent exact check of the weighted sum of all labelled monomials,
# evaluating the unnormalized first-KdV recursion at x_1=...=x_n=1.
@cache
def at_ones(g,m):
    if m == 1:
        return F(1,24**g*fac[g])
    genus = F(m**3,12)*at_ones(g-1,m) if g else 0
    split = sum(comb(m,i)*i*i*(m-i)**2*at_ones(h,i)*at_ones(g-h,m-i)
                for i in range(1,m) for h in range(g+1))
    return (genus + split/(2*m))/(2*g+m-1)

total = F(0)
hist = Counter()
best = None
for t in shapes:
    f = integral(t)
    assert f > 0
    total += (fac[n]//prod(fac[k] for k in Counter(t).values()))*f
    if t[-1] >= 2:
        e = v5(f.denominator)
        hist[e] += 1
        if best is None or e > best[0]:
            best = (e,t,f)
assert total == at_ones(G,n)
print("eligible partitions:", sum(hist.values()), "denominator-exponent histogram:", sorted(hist.items()))
print("maximum, tuple, reduced integral:", best[0], best[1], str(best[2]))
print("exponents above", q, ":", sum(count for e,count in hist.items() if e > q))
```

```python
from functools import cache
from itertools import permutations
from math import comb, factorial
import sympy as sp

N = sp.Symbol("N")
pairs = [(u, v) for u in range(6) for v in range(6)]
one = {(0, 0): 1}

@cache
def entry(n):
    # S[k] is the Faulhaber polynomial sum_{h=0}^{n-1} h^k at n.
    S = [n]
    for k in range(1, 11):
        t = n**(k+1) - sum(comb(k+1, j)*S[j] for j in range(k))
        assert t % (k+1) == 0
        S.append(t // (k+1))

    p, e = {}, {(0, 0): 1}
    for u, v in sorted(pairs, key=sum)[1:]:
        k = u + v
        t = sum((-1)**j * comb(v, j) * n**(v-j) * S[u+j]
                for j in range(v+1))
        if u == 0:
            t -= n**v  # omit h=0
        p[u, v] = comb(k, u) * t
        t = sum((-1)**(i+j-1) * p[i, j] * e[u-i, v-j]
                for i in range(u+1) for j in range(v+1) if i+j)
        assert t % k == 0
        e[u, v] = t // k
    return e

def mul(f, g):
    return {(u, v): sum(f.get((u-i, v-j), 0)*g.get((i, j), 0)
                        for i in range(u+1) for j in range(v+1))
            for u, v in pairs}

# Check the Newton layers directly against (8.1), including P_0.
for n in range(17):
    q = one
    for h in range(1, n):
        q = mul(q, {(0, 0): 1, (1, 0): h, (0, 1): n-h})
    assert all(q.get(k, 0) == entry(n)[k] for k in pairs)

@cache
def parity_sums(n):
    sums = [0, 0]
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i in range(4)
                     for j in range(i+1, 4)) % 2
        f = [entry(n+i+j) for i, j in enumerate(perm)]
        left, right = mul(f[0], f[1]), mul(f[2], f[3])
        sums[parity] += sum(left[u, v]*right[5-u, 5-v] for u, v in pairs)
    return tuple(sums)

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    while out and out[-1] == 0:
        out.pop()
    return out

# Each degree-k entry layer has index degree <= 2k by Newton's identities.
# Thus 21 evaluations determine each degree-10 parity sum without assuming
# the predicted degree drop to eight in their difference.
samples = [parity_sums(n) for n in range(21)]
even, odd = (differences(list(col)) for col in zip(*samples))
c = differences([a-b for a, b in samples])
C = sp.Poly(sum(sp.Rational(t, factorial(k))*sp.prod(N-i for i in range(k))
                for k, t in enumerate(c)), N)
for n in (37, 1000):
    a, b = parity_sums(n)
    assert a == sum(d*comb(n, k) for k, d in enumerate(even))
    assert b == sum(d*comb(n, k) for k, d in enumerate(odd))
    assert C.eval(n) == a-b

print("C(N) factored:", sp.factor(C.as_expr()))
print("C(N) coefficients of binom(N,k), k ascending:", c)
print("C(0), C(1), C(2):", [C.eval(n) for n in range(3)])
for name, d in (("even", even), ("odd", odd)):
    print(name, "degree, leading coefficient:",
          len(d)-1, sp.Rational(d[-1], factorial(len(d)-1)))
print("relative margin leading constant:",
      C.LC() / sp.Rational(even[-1], factorial(len(even)-1)))

if C.LC() > 0:
    s = 0
    while True:
        d = differences([C.eval(s+i) for i in range(C.degree()+1)])
        if all(t >= 0 for t in d) and d[0] > 0:
            break
        s += 1
    print("strictly positive for N >=", s, "by shifted binomial coefficients:", d)
    print("remaining exact cases:", [(n, C.eval(n)) for n in range(s)])
```

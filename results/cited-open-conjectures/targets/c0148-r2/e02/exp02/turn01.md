```python
from itertools import permutations, product
from math import factorial, prod
import sympy as sp

q = sp.Symbol("q")
delta = (3, 2, 1, 0)
perms = [(r, (-1)**sum(r[i] < r[j] for i in range(4) for j in range(i+1, 4)))
         for r in permutations(delta)]

def interpolate(values, start=2):
    # Consecutive integer samples of a polynomial in Z[x].
    a, newton = list(values), []
    for k in range(len(values)):
        c, rem = divmod(a[0], factorial(k))
        assert rem == 0
        newton.append(c)
        a = [y-x for x, y in zip(a, a[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        b = [0] + p
        for j, c in enumerate(p):
            b[j] -= (start+k)*c
        b[0] += newton[k]
        p = b
    return p

def scan(h):
    mu = (2*h+3, h+2, 1, 0)
    first = (2*h+1, h+2, 2, 1)
    n = sum(mu)
    S = sum((i+1)*v for i, v in enumerate(mu))
    A = sum(v*(v-1)//2 for v in mu)
    cells = [(v-j, sum(w >= j for w in mu[i+1:]))
             for i, v in enumerate(mu) for j in range(1, v+1)]

    states = []
    for a, b, c in product(range(5), repeat=3):
        v = (mu[0]-a, mu[1]+a-b, mu[2]+b-c, c)
        if all(v[i] >= v[i+1] for i in range(3)):
            states.append(v)
    states.sort(reverse=True)
    index = {v: i for i, v in enumerate(states)}
    targets = [first] + [v for v in states if v[3] and v != first]
    assert states[0] == mu and first in index

    # In [x^(v+delta)] Delta(D-E_mu)J, the r term has multiplier
    # sign(r)*(sum_i q^beta_i t^r_i - E_mu), beta=v+delta-r.
    rows = []
    for i, v in enumerate(states):
        row = []
        for r, sign in perms:
            beta = tuple(v[j]+delta[j]-r[j] for j in range(4))
            w = tuple(sorted(beta, reverse=True))
            if min(beta) < 0 or w not in index:
                continue
            j = index[w]
            if r == delta:
                assert j == i and sign == 1
            else:
                assert j < i
                row.append((j, sign, tuple(beta[r.index(k)] for k in range(4))))
        rows.append(row)

    # By (2.5), deg_q J <= A (maximum major index on mu'),
    # deg_t J <= S (number of triples on mu', plus n signs).
    # Thus this grid recovers the generic polynomial, not just its values.
    by_target = {v: [] for v in targets}
    for Q in range(2, A+3):
        qp = [Q**a for a in range(mu[0]+1)]
        lead = tuple(qp[a] for a in reversed(mu))
        qr = [[(j, sign, tuple(qp[a]-lead[k] for k, a in enumerate(exps)))
               for j, sign, exps in row] for row in rows]
        samples = {v: [] for v in targets}
        for T in range(2, S+3):
            tp = [T**k for k in range(4)]
            E = sum(x*y for x, y in zip(lead, tp))
            J = [prod(1-qp[a]*tp[l+1] for a, l in cells)]
            for i, v in enumerate(states[1:], 1):
                rhs = sum(sign*J[j]*(d[0]+T*(d[1]+T*(d[2]+T*d[3])))
                          for j, sign, d in qr[i])
                den = E-sum(qp[v[k]]*tp[3-k] for k in range(4))
                val, rem = divmod(rhs, den)
                assert rem == 0
                J.append(val)
            for v in targets:
                i = index[v]
                samples[v].append(J[i]+sum(sign*J[j] for j, sign, _ in rows[i]))
        for v in targets:
            by_target[v].append(interpolate(samples[v]))

    denom = sp.Poly((q-1)**n, q)
    C = sp.Poly(1, q)
    for a, l in cells:
        m = a+1-h*l
        assert m > 0
        C *= sp.Poly.from_list([1]*m, q)
    print("h, mu, n, shift, states, four-part targets:",
          h, mu, n, h*S, len(states), len(targets))
    zero, negative, nonzero = [], [], []
    for v in targets:
        numerator = [0]*(A+h*S+1)
        for b, col in enumerate(zip(*by_target[v])):
            for a, coeff in enumerate(interpolate(col)):
                numerator[a+h*(S-b)] += coeff
        F = sp.Poly.from_list(numerator[::-1], q).exquo(denom)
        if F.is_zero:
            zero.append(v)
            continue
        terms = sorted((i, int(c)) for (i,), c in F.terms())
        bad = [(i, c) for i, c in terms if c < 0]
        if bad:
            negative.append((v, bad[0]))
        lo, hi = terms[0][0], terms[-1][0]
        nonzero.append((v, lo, hi, len(terms), min(c for _, c in terms)))
        if v == first or bad:
            print("target", v, "factorization:", sp.factor(F.as_expr()))
        R, rem = F.div(C)
        if rem.is_zero:
            print("target", v, "F/(q^lo*C):", lo,
                  tuple(int(R.nth(i)) for i in range(lo, R.degree()+1)))
    print("starting target:", first, "zero" if first in zero else "nonzero")
    print("zero targets:", zero)
    print("nonzero (target, lo, hi, occupied degrees, minimum occupied coefficient):", nonzero)
    print("negative witnesses:", negative, flush=True)

for h in (2, 3):
    scan(h)
```

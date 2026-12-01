```python
from functools import cache
from math import comb, factorial
import sympy as sp

def differences(v):
    v = list(v)
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

@cache
def gamma_table(q):
    @cache
    def gaussian(a, i):
        if i == 0 or i == a:
            return 1
        return gaussian(a-1, i-1) + q**i * gaussian(a-1, i)

    @cache
    def flags(a, b, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(gaussian(a, i) * comb(b, k-i) * flags(i, k-i, rest)
                   for i in range(max(0, k-b), min(k, a)+1))

    def direct(n):
        h = [flags(7, n, mask) for mask in range(64)]
        for bit in (1, 2, 4, 8, 16, 32):
            for m in range(64):
                if m & bit:
                    h[m] -= h[m ^ bit]
        g = [0]*4
        for s in range(32):
            if not (s & (s << 1)):
                g[s.bit_count()] += h[63 ^ s]
        return tuple(g)

    rows = [direct(n) for n in range(7)]
    assert rows[0][0] == q**21
    table = tuple(tuple(differences(col)) for col in zip(*rows))
    assert evaluate(table, 9) == direct(9)
    return table

def evaluate(table, n):
    return tuple(sum(c * comb(n,j) for j,c in enumerate(row)) for row in table)

def disc(g):
    a,b,c,d = g  # G(t) = a + bt + ct^2 + dt^3
    return b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d

@cache
def falling_rows(d):
    rows = []
    p = [1]
    for j in range(d+1):
        rows.append([c * (factorial(d)//factorial(j)) for c in p])
        p = [u-j*v for u,v in zip([0]+p, p+[0])]
    return rows

def powers(newton):
    # Return ordinary coefficients, in ascending order, multiplied by d!.
    d = len(newton)-1
    out = [0]*(d+1)
    for b,row in zip(newton, falling_rows(d)):
        for i,c in enumerate(row):
            out[i] += b*c
    return out

@cache
def disc_newton(q):
    table = gamma_table(q)
    return differences(disc(evaluate(table,n)) for n in range(25))

def summarize(name, mat):
    neg = [(i,j) for i,row in enumerate(mat) for j,c in enumerate(row) if c < 0]
    pos = sum(c > 0 for row in mat for c in row)
    print(name, "positive:", pos, "negative:", len(neg),
          "first negative indices:", neg[:6], "constant positive:", mat[0][0] > 0)

def run():
    x = sp.Symbol('n')
    qs = [2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,101,128,256,1024,65536]
    no_roots = []
    for q in qs:
        gtab = gamma_table(q)
        coeff = powers(disc_newton(q))
        if coeff[0] > 0 and min(coeff) >= 0:
            no_roots.append(q)
            continue
        p = sp.Poly.from_list(coeff[::-1], x).primitive()[1]
        intervals = p.intervals(inf=0, eps=sp.Rational(1,8))
        if not intervals:
            assert p.eval(0) > 0
            no_roots.append(q)
            continue
        print("q:", q, "nonnegative root isolators with multiplicities:", intervals)
        candidates = {0}
        for (lo,hi),mult in intervals:
            for endpoint in (lo,hi):
                k = int(sp.floor(endpoint))
                candidates.update(range(max(0,k-1),k+3))
        for n in sorted(candidates):
            g = evaluate(gtab,n)
            if disc(g) < 0:
                print("COUNTEREXAMPLE q,n:", q,n, "G ascending:",g, "disc:",disc(g))
                return
    print("Strictly positive discriminant for all real n >= 0 at q:", no_roots)
    for n in (0,1,6):
        g = evaluate(gamma_table(2),n)
        print("q=2 n=",n,"G ascending:",g,"disc:",disc(g))

    # Gaussian degrees telescope: i(a-i) <= C(a,2)-C(i,2).
    # Thus deg_q(gamma_k) <= 21, deg_q(disc) <= 84; deg_n(disc) <= 24.
    # Row i, column j below multiplies binom(q-2,i) binom(n,j).
    rows = [disc_newton(q) for q in range(2,87)]
    joint = list(zip(*(differences(col) for col in zip(*rows))))
    qcheck,ncheck = 97,31
    assert sum(c*comb(qcheck-2,i)*comb(ncheck,j)
               for i,row in enumerate(joint) for j,c in enumerate(row)
               ) == disc(evaluate(gamma_table(qcheck),ncheck))
    summarize("D, binomial/binomial",joint)
    semipower = [powers(row) for row in joint]
    summarize("24! D, binomial/power",semipower)
    fullpower = list(zip(*(powers(col) for col in zip(*semipower))))
    summarize("84! 24! D, power/power in (q-2,n)",fullpower)
    for k in range(4):
        rows = [gamma_table(q)[k] for q in range(2,24)]
        h = list(zip(*(differences(col) for col in zip(*rows))))
        summarize("gamma_"+str(k)+", binomial/binomial",h)

run()
```

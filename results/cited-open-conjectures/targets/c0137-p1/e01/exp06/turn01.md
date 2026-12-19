```python
from collections import Counter
from sympy import Poly, ZZ, cyclotomic_poly, primerange, symbols

x = symbols("x")

def autocorr(w):
    a = Counter()
    for i, u in w.items():
        for j, v in w.items():
            if j >= i:
                a[j-i] += u*v
    return {h: v for h, v in a.items() if v}

def poly(w):
    return Poly.from_dict({(i,): c for i, c in w.items()}, x, domain=ZZ)

def search(p):
    D = 2*p + 1
    N = {0: -2, 2: -1, p+1: 2, p+2: 1, D-1: -1, D: 1}
    target = autocorr(N)
    hits = []
    stats = Counter()

    def visit(w, first, energy):
        stats["nodes"] += 1
        # x^3-1 divides N, hence each cube root of unity is also a root
        # of W: at such a root WW* is a unit times |W|^2.
        sums = [0, 0, 0]
        for i, v in w.items():
            sums[i % 3] += v
        if sum(map(abs, sums)) > energy:
            return

        a = autocorr(w)
        if not energy:
            if a == target:
                hits.append(w)
            return

        # At lag D-k the next two coefficients contribute w[k]-2*w[D-k].
        # All more interior, still unassigned positions contribute nothing.
        k = min((D-h for h in a.keys() | target.keys()
                 if first <= D-h <= p and a.get(h, 0) != target.get(h, 0)),
                default=p+1)
        if energy >= 5:
            # At any earlier matched lag the only nonzero choices are (+/-2,+/-1).
            for t in range(first, k):
                for b in (-1, 1):
                    visit(w | {t: 2*b, D-t: b}, t+1, energy-5)
        if k <= p:
            delta = target.get(D-k, 0) - a.get(D-k, 0)
            for b in range(-2, 3):
                u = delta + 2*b
                cost = u*u + b*b
                if cost <= energy:
                    extra = {i: c for i, c in ((k, u), (D-k, b)) if c}
                    visit(w | extra, k+1, energy-cost)

    visit({0: -2, D: 1}, 1, target[0]-5)
    assert N in hits
    return N, [w for w in hits if w != N], stats["nodes"]

ps = [503] + [int(p) for p in primerange(5, 1000) if p != 503]
total = exceptions = 0
for p in ps:
    N, others, nodes = search(p)
    total += nodes
    if p == 503 or others:
        S = (cyclotomic_poly(p, x, polys=True) +
             cyclotomic_poly(3*p, x, polys=True)).set_domain(ZZ)
        assert S * Poly(x**3-1, x, domain=ZZ) == poly(N)
        C = S.gcd(Poly(x**(p-1)-1, x, domain=ZZ))
        print("p, degree(S), cyclotomic gcd, nodes, alternative W:",
              p, S.degree(), C.as_expr(), nodes, len(others), flush=True)
        if p == 503:
            print("seed nonzero autocorrelations (lag,value):",
                  sorted(autocorr(N).items()), flush=True)
        for w in others:
            G = S.gcd(poly(w))
            H = S.exquo(G)
            assert G*H == S
            print("W:", sorted(w.items()), "factor degrees:", G.degree(), H.degree())
            if G.degree() > 0 and H.degree() > 0 and C.degree() == 0:
                print("CERTIFICATE: p =", p, "G coefficients (descending):", G.all_coeffs(),
                      "H = (Phi_p + Phi_(3p))/G", flush=True)
    exceptions += bool(others)
print("Completed: primes 5 <= p < 1000:", len(ps),
      "parameters with alternative W:", exceptions, "total nodes:", total)
```

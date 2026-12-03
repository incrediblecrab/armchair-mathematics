```python
from collections import Counter
from itertools import product
import sympy as sp

q = sp.Symbol("q")

# B(a,b) = 1-q^a t^b; E(a,b) = t^b-q^a.
def times_factor(p, f):
    kind, a, b = f
    u, v = ((0, 0), (a, b)) if kind == "B" else ((0, b), (a, 0))
    out = {(x+u[0], y+u[1]): c for (x,y), c in p.items()}
    for (x,y), c in p.items():
        k = (x+v[0], y+v[1])
        out[k] = out.get(k, 0) - c
        if not out[k]:
            del out[k]
    return out

def exact_div_B(p, f):
    if not p:
        return {}
    kind, a, b = f
    assert kind == "B" and a+b > 0
    out = {}
    for x in range(max(x for x,y in p)-a+1):
        for y in range(max(y for x0,y in p)-b+1):
            c = p.get((x,y), 0) + out.get((x-a,y-b), 0)
            if c:
                out[x,y] = c
    assert times_factor(out, f) == p
    return out

def arm_leg(shape, i, j):
    return shape[i]-j-1, sum(w > j for w in shape[i+1:])

def strip_term(mu, nu):
    changed = [(i,j) for i,w in enumerate(mu) for j in range(nu[i],w)]
    rows = {i for i,j in changed}
    cols = {j for i,j in changed}
    assert len(cols) == len(changed)
    f = Counter()
    for i,w in enumerate(mu):
        for j in range(w):
            # In R\C, psi replaces both integral-form factors C by C'.
            use_prime = i in rows and j not in cols
            a,l = arm_leg(mu,i,j)
            f["B", a+int(use_prime), l+int(not use_prime)] += 1
            if j < nu[i]:
                a,l = arm_leg(nu,i,j)
                f["B", a+int(use_prime), l+int(not use_prime)] -= 1
                f["E",j,i+1] += 1
    return f

def generic_sum(terms):
    den = Counter()
    for f in terms:
        for k,m in f.items():
            den[k] = max(den[k], -m)
    total = Counter()
    for f in terms:
        exps = f.copy()
        exps.update(den)
        assert all(m >= 0 for m in exps.values())
        p = {(0,0): 1}
        for k in exps.elements():
            p = times_factor(p, k)
        total.update(p)
    p = {k:c for k,c in total.items() if c}
    for k in den.elements():
        p = exact_div_B(p, k)
    return p

def run(mu):
    n = sum(mu)
    S = sum((i+1)*w for i,w in enumerate(mu))
    terms = [[] for _ in range(4)]
    for nu in product(*(range(v,w+1) for w,v in zip(mu,mu[1:]+(0,)))):
        j = n-sum(nu)
        if j <= 3:
            terms[j].append(strip_term(mu,nu))
    N = [generic_sum(ts) for ts in terms]
    # At t=q, J_mu is a multiple of s_mu, and these nonhooks vanish on z-1.
    for p in N:
        diag = Counter()
        for (a,b),c in p.items():
            diag[a+b] += c
        assert not any(diag.values())
    print("mu", mu, "shift multiplier S", S, "strip counts", list(map(len,terms)))
    divisor = sp.Poly((q-1)**n, q, domain=sp.ZZ)
    for h in (1,2,3):
        prefix = Counter()
        for r,p in enumerate(N,1):
            for (a,b),c in p.items():
                prefix[a+h*(S-b)] += c
            if r == 1:
                continue
            sign = (-1)**(n-r+1)
            raw = {(d,):sign*c for d,c in prefix.items() if c}
            assert all(d >= 0 for d, in raw)
            P = sp.Poly.from_dict(raw, (q,), domain=sp.ZZ).exquo(divisor)
            A = {d:int(c) for (d,),c in P.as_dict().items()}
            if not A:
                print("h,r", h,r, "zero")
                continue
            lo,hi = min(A),max(A)
            bad = sorted((d,c) for d,c in A.items() if c < 0)
            print("h,r", h,r, "support", (lo,hi), "gaps", hi-lo+1-len(A),
                  "edges", (A[lo],A[hi]), "min_nonzero", min(A.values()),
                  "P(1)", sum(A.values()), "first_negative", bad[:1])

for mu in ((5,4,4,3), (6,5,5,4), (5,4,4,4,3)):
    run(mu)
```

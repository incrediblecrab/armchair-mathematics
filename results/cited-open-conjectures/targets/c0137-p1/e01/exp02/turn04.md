```python
from collections import Counter
import sympy as s

x = s.symbols("x")
ps = list(s.primerange(7, 258))
Dmax = 4*(ps[-1]-1)

# k <= 2*d^2, so at these degrees k has at most seven distinct prime factors.
# Consequently k/phi(k) <= prod(h/(h-1) for the first seven primes) < 6.
hs = list(s.primerange(2, 20))
assert 2*Dmax**2 < s.prod(hs)
assert s.prod(hs[:-1]) < 6*s.prod(h-1 for h in hs[:-1])
indices = {}
for k, d in enumerate(s.sieve.totientrange(1, 6*Dmax+1), 1):
    indices.setdefault(d, []).append(k)

def base(p):
    A = s.cyclotomic_poly(15*p, x, polys=True)
    a = list(map(int, A.all_coeffs()))[::-1]
    E = a[::2]
    assert len(E) == 4*(p-1)+1 and E == E[::-1]
    return E

def witnesses(a):
    found = {}
    for ell in s.primerange(3, 1500):
        m = ell-1
        qs = [q for q in (2,3,5) if q not in found and m%q == 0]
        if not qs:
            continue
        # Evaluation on F_ell^*: reduce E and xE' modulo x^(ell-1)-1.
        v, der = [0]*m, [0]*m
        for i,c in enumerate(a):
            v[i%m] += c
            der[i%m] += i*c
        v = [c%ell for c in reversed(v)]
        der = [c%ell for c in reversed(der)]
        for r in range(2,ell):
            u = 0
            for c in v:
                u = (u*r+c)%ell
            if u:
                continue
            h = 0
            for c in der:
                h = (h*r+c)%ell
            if not h:
                continue
            for q in qs[:]:
                z = pow(r,m//q,ell)
                if z != 1:
                    found[q] = (ell,r,h*pow(r,-1,ell)%ell,z)
                    qs.remove(q)
            if not qs:
                break
        if len(found) == 3:
            break
    return found

def seed_certificate(a):
    D = (len(a)-1)//2
    P, Q = s.Poly(2,x), s.Poly(x,x)
    T = s.Poly(a[D],x)
    for j in range(1,D+1):
        T += a[D+j]*Q
        P,Q = Q, s.Poly(x,x)*Q-P
    print("seed trace T:", T.as_expr())
    print("seed trace roots in (-2,2):", T.count_roots(-2,2), "out of", D)
    assert T.eval(-2)*T.eval(2) != 0
    poss = set(range(1,D//2+1))
    for ell in s.primerange(2,150):
        fs = T.set_modulus(ell).factor_list()[1]
        ds = [g.degree() for g,e in fs for _ in range(e)]
        choices = {0}
        for d in ds:
            choices |= {j+d for j in choices}
        if poss - choices:
            print("seed trace mod",ell,"factor degrees",ds)
            poss &= choices
        if not poss:
            break
    assert not poss

certified = []
max_ell = Counter()
for p in ps:
    a = base(p)
    d = len(a)-1
    matches = [k for k in indices.get(d, ())
               if list(s.cyclotomic_poly(k,x,polys=True).all_coeffs()) == a[::-1]]
    ws = witnesses(a)
    if p == 7:
        seed_certificate(a)
        print("seed possible cyclotomic indices:", indices[d], "matches:", matches)
    if matches or len(ws) < 3:
        print("EXCEPTION p",p,"cyclotomic matches",matches,"power witnesses",ws,flush=True)
        continue
    for q,(ell,r,h,z) in ws.items():
        assert sum(c*pow(r,i,ell) for i,c in enumerate(a))%ell == 0
        assert sum(i*c*pow(r,i-1,ell) for i,c in enumerate(a) if i)%ell == h != 0
        assert pow(r,(ell-1)//q,ell) == z != 1
        max_ell[q] = max(max_ell[q],ell)
    certified.append(p)
    if p == 7 or p >= 101:
        print(p, "witnesses (ell,r) for q=2,3,5:", [ws[q][:2] for q in (2,3,5)],
              flush=True)
print("Non-cyclotomic base and all three local obstructions:", len(certified),
      "of",len(ps),"; largest witness primes:",dict(max_ell))
```

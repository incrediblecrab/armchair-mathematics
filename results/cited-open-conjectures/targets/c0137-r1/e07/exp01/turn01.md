```python
from sympy import Poly, symbols, primerange, factorint, cyclotomic_poly

t = symbols("t")
primes = tuple(map(int, primerange(2, 49)))

def evaluate(k, template):
    M = 1 << k
    mask = M - 1
    # In the quadratic ring, z^2 = B*z + C. Coefficients are low first.
    def remainder(f, B, C, mod):
        u = v = 0
        for h in reversed(f):
            u, v = (h + C*v) % mod, (u + B*v) % mod
        return u, v

    if template == "quartic":
        f = (2, 0, -3, 0, 2)
        C = 0
        for j in range(1, k):
            bit = 1 << j
            C, = [c for c in (C, C+bit)
                  if (2*c*c - 3*c + 2) % (2*bit) == 0]
        B, z, N = 0, (0, 1), 2*k
    else:
        a = template
        f = (2, a, -1, -2*a, -1, a, 2)
        B = C = 0
        if a % 2:
            r = 0
            for j in range(1, k):
                bit = 1 << j
                r, = [s for s in (r, r+bit)
                      if sum(h*s**i for i,h in enumerate(f)) % (2*bit) == 0]
            z, N = (r, 0), k
        else:
            for j in range(1, k):
                bit = 1 << j
                B, C = [(b,c) for b in (B,B+bit) for c in (C,C+bit)
                        if remainder(f,b,c,2*bit) == (0,0)][0:1] if False else (B,C)
                lifts = [(b,c) for b in (B,B+bit) for c in (C,C+bit)
                         if remainder(f,b,c,2*bit) == (0,0)]
                (B,C), = lifts
            z, N = (0, 1), 2*k

    def mul(g,h):
        u,v = g
        s,w = h
        return ((u*s+C*v*w) & mask, (u*w+v*s+B*v*w) & mask)

    def inv(g):
        u,v = g
        h = pow(u*(u+B*v)-C*v*v, -1, M)
        return ((u+B*v)*h & mask, -v*h & mask)

    one = (1,0)
    powers = [one]
    for _ in range(N):
        powers.append(mul(powers[-1],z))
    assert powers[N] == (0,0)
    assert all(sum(h*p[i] for h,p in zip(f,powers)) % M == 0 for i in (0,1))
    w = {e: ((1-u) & mask, -v & mask) for e,(u,v) in enumerate(powers[1:N],1)}
    wi = {e: inv(v) for e,v in w.items()}
    tab = {one: (">=N", (), 0)}
    cases = 1
    for L in range(1,N):
        ps = [p for p in primes if L*p < N]
        def visit(j, ds, val, picked):
            nonlocal cases
            if j == len(ps):
                tab.setdefault(val,(L,picked,1))
                tab.setdefault(inv(val),(L,picked,-1))
                cases += 2
                return
            p = ps[j]
            if L % p:
                visit(j+1,ds,val,picked)
            new = [(d*p,-s) for d,s in ds if L*d*p < N]
            nxt = val
            for d,s in new:
                nxt = mul(nxt,(w if s == 1 else wi)[L*d])
            visit(j+1,ds+new,nxt,picked+(p,))
        visit(0,[(1,1)],w[L],())

    # Independent check: evaluate actual cyclotomic polynomials by Horner.
    for n in range(2,65):
        h = (0,0)
        for coeff in cyclotomic_poly(n,t,polys=True).all_coeffs():
            u,v = mul(h,z)
            h = ((u+int(coeff)) & mask,v)
        assert h in tab, (n,template,k,h)

    collisions = []
    for r in tab:
        s = (-r[0] & mask, -r[1] & mask)
        if r <= s and s in tab:
            collisions.append((tab[r],tab[s]))
    return (B,C,z), cases, len(tab), len(collisions), collisions[:2]

cubics = [a for a in range(-6,7)
          if Poly((2*t+a)*(t*t-4)+t,t).is_irreducible]
print("irreducible cubic parameters:",cubics)
for template in ["quartic"] + cubics:
    for k in (8,12,16,24):
        root,cases,size,hits,examples = evaluate(k,template)
        print(template,k,"(B,C,z)",root,"cases",cases,"residues",size,
              "unordered opposite pairs",hits,"examples",examples,flush=True)
```

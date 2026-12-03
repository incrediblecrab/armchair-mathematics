```python
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import product
from math import comb, prod
import sympy as sp

x = sp.symbols("x")
Flist = [(1,*c,1) for c in [
    (-1,0,-1,0,1,0,1), (0,-1,0,0,0,1,0),
    (0,1,0,0,0,-1,0), (1,0,1,0,-1,0,-1)]]

def measure_witness(c):
    # After s Graeffe steps, |c_k| <= binom(8,k) M(F)^(2^s).
    for s in range(9):
        for k,a in enumerate(c):
            if abs(a)*10**(2**s) > comb(8,k)*13**(2**s):
                return s,k,a
        c = [sum((-1)**i*c[i]*c[2*k-i]
                 for i in range(max(0,2*k-8),min(8,2*k)+1)) for k in range(9)]
    raise ArithmeticError("no certified measure bound")

# For r_i=min(|alpha_i|,1/|alpha_i|), bounding the off-diagonal terms
# in |Res(F,F*)| gives 1 <= 2^64 M^16 prod(1-r_i).
# Mobius' formula then gives M^(h(j)-16) <= 2^72 R_j^(1/2^(omega(j)-1)).
# For m=n*p^a, Phi_m divides sum_{t=0}^{p-1} x^(t*m/p), which is p
# modulo Phi_n. Thus opposite remainders imply Phi_n(alpha)|p and R_j<=p^8.
# Also p<=2*h(m)+1, since only the prime 2 can lower prod((q-1)/2).
assert 13**(207-16) > 10**(207-16)*2**72
assert 13**(420-16) > 10**(420-16)*2**72*841**8
assert 13*841**8 > 10*843**8
H0,H1 = 207,420

# h=2*phi/2^omega; after adjoining 2 first all remaining multipliers >=1.
primes = list(map(int, sp.primerange(2,2*H1+2)))
data = {}
def generate(n,phi,ps,start):
    if n>1:
        assert 2*phi % (1<<len(ps)) == 0
        data[n] = (2*phi//(1<<len(ps)),phi,ps)
    for i in range(start,len(primes)):
        p = primes[i]
        n1,phi1 = n*p,phi*(p-1)
        if 2*phi1 >= H1*(2<<len(ps)):
            break
        while 2*phi1 < H1*(2<<len(ps)):
            generate(n1,phi1,ps+(p,),i+1)
            n1 *= p
            phi1 *= p
generate(1,1,(),0)
ordinary = sorted(n for n,v in data.items() if v[0]<H0)
# For a nonunit resultant check the larger index m. If m=2*n with
# n odd, h(n) can exceed h(m); the smaller index need not be in data.
ratio_pairs = set()
for m,(_,_,ps) in data.items():
    for p in ps:
        n = m
        while n%p == 0:
            n //= p
            if n>1:
                ratio_pairs.add((n,m))
needed = set(ordinary) | {j for pair in ratio_pairs for j in pair}
print("ordinary indices; ratio pairs; largest index required:",
      len(ordinary),len(ratio_pairs),max(needed),flush=True)

@lru_cache(None)
def mobius_terms(n):
    ps = data[n][2] if n in data else tuple(map(int,sp.factorint(n)))
    terms = [(n,1)]
    for p in ps:
        terms += [(d//p,-s) for d,s in terms]
    return terms

def specialization(c):
    # F(b)=0 mod q, ord_q(b)>max(needed): all Mobius divisions are valid.
    for b in range(14,150):
        v = sum(a*b**k for k,a in enumerate(c))
        for q in sorted(map(int,sp.factorint(abs(v))),reverse=True):
            if q>10**7 and sp.n_order(b,q)>max(needed):
                return b,q
    raise ArithmeticError("no good specialization")

for c in Flist:
    wit = measure_witness(c)
    b,q = specialization(c)
    @lru_cache(None)
    def term(d):
        return (pow(b,d,q)-1)%q
    def residue(n):
        a=u=1
        for d,s in mobius_terms(n):
            if s==1:
                a=a*term(d)%q
            else:
                u=u*term(d)%q
        return a*pow(u,-1,q)%q
    val = {n:residue(n) for n in needed}
    by = defaultdict(list)
    candidates = set()
    for m in ordinary:
        candidates.update((n,m) for n in by[-val[m]%q])
        by[val[m]].append(m)
    candidates.update((n,m) for n,m in ratio_pairs if (val[n]+val[m])%q==0)
    f = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    hits = []
    for n,m in sorted(candidates):
        a = sp.cyclotomic_poly(n,x,polys=True)
        bpoly = sp.cyclotomic_poly(m,x,polys=True)
        S = a+bpoly
        if S.rem(f).is_zero:
            delta = abs(a.degree()-bpoly.degree())
            C = S.gcd(sp.Poly(x**delta-1,x)) if delta else None
            hits.append((n,m,sp.factor_list((S.exquo(C) if C else S).as_expr())))
    print("F ascending:",c,"Graeffe witness (s,k,a):",wit,
          "(b,q):",(b,q),"modular candidates:",len(candidates),"exact hits:",hits,flush=True)
```

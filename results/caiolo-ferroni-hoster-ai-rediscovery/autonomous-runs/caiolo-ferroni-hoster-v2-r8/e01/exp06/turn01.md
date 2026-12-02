```python
from functools import cache
from math import comb, factorial, gcd, prod
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
q = 2 + u
z = sp.Symbol("z")

@cache
def G(i, a):
    if a < 0 or a > i:
        return R.zero
    if a == 0 or a == i:
        return R.one
    return G(i-1, a-1) + q**a * G(i-1, a)

@cache
def flags(i, j, mask):
    if not mask:
        return R.one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum((G(i,a) * comb(j,r-a) * flags(a,r-a,rest)
                for a in range(max(0,r-j), min(i,r)+1)), R.zero)

def gammas(A, n0):
    n = v + n0
    B = [(720 // factorial(j)) * prod((n-k for k in range(j)), start=R.one)
         for j in range(7)]
    h = [720 * R.one]
    for mask in range(1,64):
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        h.append(sum((G(A,i) * B[r-i] * flags(i,r-i,rest)
                      for i in range(r+1)), R.zero))
    for bit in (1,2,4,8,16,32):
        for m in range(64):
            if m & bit:
                h[m] -= h[m ^ bit]
    g = [sum((h[63 ^ s] for s in range(32)
              if not (s & (s << 1)) and s.bit_count() == k), R.zero)
         for k in range(4)]
    mobius = sum(((-1)**(i+j) * q**comb(i,2) * G(A,i) * B[j]
                  for i in range(7) for j in range(7-i)), R.zero)
    assert g[0] == mobius
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(p, U, V):
    return sum(int(c) * U**i * V**j for (i,j),c in p.items())

for A,n0 in [(6,7),(7,1)]:
    g = gammas(A,n0)
    D = disc(g)
    content = gcd(*(int(c) for c in D.values()))
    coeff = {k:int(c)//content for k,c in D.items()}
    neg = sorted(k for k,c in coeff.items() if c<0)
    sample = [at(p,0,0)//720 for p in g]
    print("A,n0", A,n0, "gamma(2,n0)",sample,"disc",disc(sample), flush=True)
    print("disc(720*gamma) content",content,
          "degrees",tuple(max(k[i] for k in coeff) for i in (0,1)),
          "terms",len(coeff),"negative terms",len(neg),"first negative exponents",neg[:12],
          "primitive constant",coeff.get((0,0),0),"min primitive coefficient",min(coeff.values()),
          "gamma negative coefficient counts",[sum(c<0 for c in p.values()) for p in g],
          flush=True)
    if not neg and coeff.get((0,0),0)>0:
        print("Strictly positive on the entire admissible quadrant.", flush=True)
        continue
    for Q in (2,3,4,5,7,8,11,16,31,64,127,256,1024,65536):
        cs = [0]*25
        for (i,j),c in coeff.items():
            cs[j] += c*(Q-2)**i
        P = sp.Poly.from_list(cs[::-1], z, domain=sp.ZZ).primitive()[1]
        roots = ([] if min(cs)>=0 and cs[0]>0 else
                 P.intervals(inf=0,eps=sp.Rational(1,8)))
        print("q",Q,"sign at n0",sp.sign(P.eval(0)),
              "root isolators in n-n0",roots,flush=True)
        tests = {0}
        for (lo,hi),mult in roots:
            k = int(sp.floor(lo))
            tests.update(range(max(0,k-1),k+4))
        hit = next((k for k in sorted(tests) if P.eval(k)<0),None)
        if hit is not None:
            vgamma = [at(p,Q-2,hit)//720 for p in g]
            print("COUNTEREXAMPLE A,q,n",A,Q,n0+hit,
                  "gamma",vgamma,"discriminant",disc(vgamma),flush=True)
            break
```

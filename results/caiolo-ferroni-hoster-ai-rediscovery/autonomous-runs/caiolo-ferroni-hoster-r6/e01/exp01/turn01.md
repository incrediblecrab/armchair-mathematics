```python
from functools import cache
from math import comb, factorial
from sympy import Poly, ZZ, symbols
from sympy.polys.rings import ring

R, Q, U = ring("Q,U", ZZ)
q = Q + 2
z = symbols("z")

@cache
def gaussian(a, i):
    if i == 0 or i == a:
        return R.one
    return gaussian(a-1, i-1) + q**i * gaussian(a-1, i)

def gamma(family):
    line = family != "free"
    A, r = {"truncated line": (6, 7), "direct line": (7, 9),
            "free": (7, 7)}[family]
    scale = 1 if line else factorial(6)
    n = U + 3

    def line_weight(b, j):
        return n if (b, j) == (2, 1) else 1

    @cache
    def below(a, b, mask):
        if not mask:
            return R.one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum((gaussian(a, k-j) *
                    (line_weight(b, j) if line else comb(b, j)) *
                    below(k-j, j, rest)
                    for j in range(max(0, k-a), min(k, b)+1)), R.zero)

    # For the free family, the first Boolean step has weight binom(m,j).
    # All subsequent steps start at a fixed j <= 6.
    weights = []
    falling = R.one
    for j in range(7):
        weights.append(falling * (factorial(6)//factorial(j)))
        falling = falling * (U-j)

    def flags(mask):
        if line:
            return below(A, 2, mask)
        if not mask:
            return scale * R.one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum((gaussian(A, k-j) * weights[j] * below(k-j, j, rest)
                    for j in range(k+1)), R.zero)

    full = (1 << (r-1))-1
    beta = [flags(mask) for mask in range(full+1)]
    for i in range(r-1):
        bit = 1 << i
        for mask in range(full+1):
            if mask & bit:
                beta[mask] = beta[mask] - beta[mask ^ bit]
    g = [R.zero for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            j = S.bit_count()
            g[j] = g[j] + beta[full ^ S]
    return g, scale

def discriminant(g):
    if len(g) == 4:
        a,b,c,d = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d, 1
    a,b,c,d,e = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return 4*I**3-J**2, 27

def val(p, h, u):
    return sum(int(c)*h**i*u**j for (i,j),c in p.items())

def variations(ss):
    ss = [s for s in ss if s]
    return sum(a*b < 0 for a,b in zip(ss,ss[1:]))

def sturm(g):
    P = Poly.from_list(g[::-1], z, domain=ZZ).to_field().sqf_part()
    chain = P.sturm()
    return (P.degree(),
            variations([p.LC()*(-1)**p.degree() for p in chain]),
            variations([p.eval(0) for p in chain]))

def shift_u(p, v):
    out = {}
    for (i,j), c in p.items():
        for k in range(j+1):
            key = i,k
            out[key] = out.get(key,0) + c*comb(j,k)*v**(j-k)
    return {key:c for key,c in out.items() if c}

for fam in ["truncated line", "direct line", "free"]:
    g, scale = gamma(fam)
    D, den = discriminant(g)
    d = len(g)-1
    print("\nFAMILY", fam, flush=True)
    for u in (0,1):
        vals = [val(p,0,u) for p in g]
        assert all(w % scale == 0 for w in vals)
        vals = [w//scale for w in vals]
        print("q=2,", ("m" if fam=="free" else "n"), "=", (u if fam=="free" else u+3),
              "gamma=", vals, "disc(C)=", val(D,0,u)//(den*scale**(2*d-2)),
              "squarefree degree,V(-inf),V(0)=", sturm(vals))
    print("discriminant bidegree", tuple(max(mon[i] for mon in D) for i in (0,1)),
          "terms", len(D), "negative coefficients", sum(c<0 for c in D.values()),
          "constant positive", val(D,0,0)>0, flush=True)
    if all(c>=0 for c in D.values()) and val(D,0,0)>0:
        print("Strictly positive discriminant on entire parameter orthant.", flush=True)
        continue
    for v in (1,3,6,12,32):
        shifted = shift_u(D,v)
        if all(c>=0 for c in shifted.values()) and val(D,0,v)>0:
            exceptions = [u for u in range(v)
                          if val(D,0,u)<=0 or
                          any(sum(c*u**j for (h,j),c in D.items() if h==i)<0
                              for i in range(max(h for h,j in D)+1))]
            print("positive coefficient certificate for U >=",v,
                  "; unresolved smaller U by coefficient test:",exceptions,flush=True)
            break
    fields = [2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,256,1024]
    unresolved = []
    hit = False
    for field in fields:
        h = field-2
        dc = [sum(int(c)*h**i for (i,j),c in D.items() if j==k)
              for k in range(max(j for i,j in D)+1)]
        if dc[0]>0 and min(dc)>=0:
            continue
        unresolved.append(field)
        for u in sorted(set(range(101)) | {field**k+t for k in range(1,7)
                                             for t in (-1,0,1) if field**k+t>=0}):
            vals = [val(p,h,u)//scale for p in g]
            sd,vminus,vzero = sturm(vals)
            if vminus-vzero < sd:
                print("CANDIDATE",fam,"q",field,"U",u,"gamma",vals,
                      "disc",sum(c*u**i for i,c in enumerate(dc))//(den*scale**(2*d-2)),
                      "Sturm",(sd,vminus,vzero),flush=True)
                hit = True
                break
        if hit:
            break
    print("sampled q not certified for all U by univariate coefficient signs:",unresolved,flush=True)
```

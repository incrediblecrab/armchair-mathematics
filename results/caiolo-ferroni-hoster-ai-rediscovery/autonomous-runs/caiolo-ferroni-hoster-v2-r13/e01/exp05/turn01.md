```python
from functools import cache
from sympy import ZZ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, Q, S = ring("q,s", ZZ)
one, zero = R.one, R.zero
z = symbols("z")

@cache
def gaussian(field, n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    t = (Q, S)[field]
    return gaussian(field, n-1, k-1) + t**k * gaussian(field, n-1, k)

@cache
def component(field, a, f, i, e):
    through = gaussian(field, a-1, i-1) if f and i else zero
    return through if e else gaussian(field, a, i) - through

def gamma(n, d, r, delete):
    top = (n, d, 1)
    rank = lambda v: v[0] + v[1] - v[2]
    interior = sorted(
        ((i,j,e) for e in (0,1)
         for i in range(e, n+e) for j in range(e, d+e)
         if 0 < i+j-e < r and not (delete and (i,j,e) == (1,1,1))),
        key=rank)
    flags = {}
    for v in interior + [top]:
        a,b,f = v
        row = {0: one}
        for u, lower_flags in flags.items():
            i,j,e = u
            if rank(u) >= rank(v) or i > a or j > b or e > f:
                continue
            w = component(0,a,f,i,e) * component(1,b,f,j,e)
            if not w:
                continue
            bit = 1 << (rank(u)-1)
            for mask, count in lower_flags.items():
                key = mask | bit
                row[key] = row.get(key, zero) + w*count
        flags[v] = row
    full = (1 << (r-1)) - 1
    h = [flags[top].get(mask, zero) for mask in range(full+1)]
    for k in range(r-1):
        bit = 1 << k
        for mask in range(full+1):
            if mask & bit:
                h[mask] = h[mask] - h[mask ^ bit]
    g = [zero for _ in range((r-1)//2+1)]
    for mask in range(1 << (r-2)):
        if not (mask & (mask << 1)):
            k = mask.bit_count()
            g[k] = g[k] + h[full ^ mask]
    return g

def discriminant(g):
    if len(g) == 3:
        c,b,a = g
        return b*b - 4*a*c
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def substitute(p, a, b):
    ap = [a**i for i in range(max(i for i,j in p)+1)]
    bp = [b**j for j in range(max(j for i,j in p)+1)]
    return sum((c * ap[i] * bp[j] for (i,j),c in p.items()), zero)

def specialize(p, q):
    out = {}
    for (i,j),c in p.items():
        out[j,] = out.get((j,),0) + c*q**i
    return Poly.from_dict(out, (z,), domain=ZZ)

def sign_certificate(p):
    return (len(p), sum(c < 0 for c in p.values()), int(p.get((0,0),0)))

for name,n,d,r,delete,lo in [
    ("2-sum",3,4,6,True,2),
    ("truncated connection",4,4,6,False,2),
    ("attached line",6,2,7,False,1),
]:
    g = gamma(n,d,r,delete)
    if delete:
        assert g[0] == Q**3*S**6 - Q*S**3
    if name == "attached line":
        assert g[0] == Q**15*S
        assert all(max(j for i,j in v) <= 1 for v in g)
    D = discriminant(g)
    g22 = [int(specialize(v,2).eval(2)) for v in g]
    print("\n", name, "Gamma(2,2), ascending:", g22,
          "disc:", specialize(D,2).eval(2))
    print("Gamma at q=2, second parameter symbolic:",
          [v.as_expr() for v in (specialize(p,2) for p in g)])
    print("disc bidegree:", (max(i for i,j in D), max(j for i,j in D)))
    shifted = substitute(D, 2+Q, lo+S)
    cert = sign_certificate(shifted)
    print("D(2+u,lo+v): (#nonzero coeffs,#negative,constant)", cert)
    if cert[1]:
        for label,a,b in [("v>=u",Q,Q+S),("u>=v",Q+S,S)]:
            print(label, sign_certificate(substitute(shifted,a,b)))
    qs = ([2,4,8,16,32,64,256,2**16] if name == "truncated connection"
          else [2,3,4,5,7,8,11,16,31,64,127,256,1024,2**16])
    if not cert[1] and cert[2] > 0:
        qs = [2]
    for q in qs:
        dp = specialize(D,q)
        roots = dp.intervals(inf=lo, eps=Rational(1,100000))
        print("q =",q,"D(lo) sign =",int(dp.eval(lo)>0) if isinstance(dp.eval(lo)>0,bool)
              else (1 if dp.eval(lo)>0 else -1 if dp.eval(lo)<0 else 0),
              "isolators on allowed ray:", roots)
```

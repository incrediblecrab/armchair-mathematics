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

def gamma(fam):
    line = fam != "free"
    A, r = {"truncated line": (6,7), "direct line": (7,9), "free": (7,7)}[fam]
    scale = 1 if line else factorial(6)
    @cache
    def below(a,b,mask):
        if not mask:
            return R.one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum((gaussian(a,k-j) *
                    ((U+3 if (b,j)==(2,1) else 1) if line else comb(b,j)) *
                    below(k-j,j,rest)
                    for j in range(max(0,k-a),min(k,b)+1)), R.zero)

    weights = []
    falling = R.one
    for j in range(7):
        weights.append(falling * (factorial(6)//factorial(j)))
        falling = falling * (U-j)

    def flags(mask):
        if line:
            return below(A,2,mask)
        if not mask:
            return scale * R.one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum((gaussian(A,k-j)*weights[j]*below(k-j,j,rest)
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
        if not S & (S << 1):
            j = S.bit_count()
            g[j] = g[j] + beta[full ^ S]
    return g, scale

def discriminant(g):
    if len(g)==4:
        a,b,c,d = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d, 1
    a,b,c,d,e = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return 4*I**3-J**2, 27

def val(p,h,u):
    return sum(int(c)*h**i*u**j for (i,j),c in p.items())

def variations(ss):
    signs = [1 if s>0 else -1 for s in ss if s!=0]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(g):
    P = Poly.from_list(g[::-1],z,domain=ZZ).to_field().sqf_part()
    chain = P.sturm()
    return (P.degree(), variations([p.LC()*(-1)**p.degree() for p in chain]),
            variations([p.eval(0) for p in chain]))

def shift_u(p,v):
    out = {}
    for (i,j),c in p.items():
        for k in range(j+1):
            key = i,k
            out[key] = out.get(key,0) + int(c)*comb(j,k)*v**(j-k)
    return {key:c for key,c in out.items() if c}

def fixed_u(p,u):
    out = {}
    for (i,j),c in p.items():
        out[i] = out.get(i,0) + int(c)*u**j
    return out

for fam in ["truncated line","direct line","free"]:
    g, scale = gamma(fam)
    D, den = discriminant(g)
    d = len(g)-1
    print("\nFAMILY",fam,flush=True)
    for u in (0,1):
        vs = [val(p,0,u) for p in g]
        assert all(w%scale==0 for w in vs)
        vs = [w//scale for w in vs]
        disc = val(D,0,u)//(den*scale**(2*d-2))
        assert disc == Poly.from_list(vs,z).discriminant()
        print("q=2,",("m" if fam=="free" else "n"),"=",(u if fam=="free" else u+3),
              "gamma=",vs,"disc(C)=",disc,"Sturm(degree,V(-inf),V(0))=",sturm(vs),flush=True)
    print("discriminant bidegree",tuple(max(mon[i] for mon in D) for i in (0,1)),
          "terms",len(D),"negative coefficients",sum(1 for c in D.values() if c<0),
          "constant",val(D,0,0),flush=True)
    certified = False
    for v in (0,1,3,6,12,32):
        shifted = shift_u(D,v)
        if min(shifted.values())>=0 and val(D,0,v)>0:
            exc = [u for u in range(v)
                   if min(fixed_u(D,u).values())<0 or val(D,0,u)<=0]
            print("positive discriminant for all Q>=0,U>=",v,
                  "; uncertified integer U below cutoff:",exc,flush=True)
            print("gamma signs on same shifted orthant and discrete slices:",
                  [(min(shift_u(p,v).values())>0 and val(p,0,v)>0 and
                    all(min(fixed_u(p,u).values())>=0 and val(p,0,u)>0 for u in range(v)))
                   for p in g],flush=True)
            certified = not exc
            break
    if certified:
        continue
    fields = [2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,256,1024]
    unresolved = []
    for field in fields:
        h = field-2
        dc = [sum(int(c)*h**i for (i,j),c in D.items() if j==k)
              for k in range(max(j for i,j in D)+1)]
        if dc[0]>0 and min(dc)>=0:
            continue
        P = Poly.from_list(dc[::-1],z,domain=ZZ)
        if P.eval(0)>0 and P.count_roots(0,float("inf"))==0:
            continue
        unresolved.append(field)
        us = set(range(101)) | {field**k+t for k in range(1,8)
                                for t in (-1,0,1) if field**k+t>=0}
        for (lo,hi),mult in P.intervals(eps=1):
            k = int(lo)
            us.update(i for i in range(k-2,k+5) if i>=0)
        for u in sorted(us):
            vs = [val(p,h,u)//scale for p in g]
            sd,vminus,vzero = sturm(vs)
            if vminus-vzero < sd:
                print("CANDIDATE",fam,"q",field,"U",u,"gamma",vs,
                      "disc",P.eval(u)//(den*scale**(2*d-2)),
                      "Sturm",(sd,vminus,vzero),flush=True)
                break
        else:
            continue
        break
    print("sampled q with discriminant zeros on U>=0:",unresolved,flush=True)
```

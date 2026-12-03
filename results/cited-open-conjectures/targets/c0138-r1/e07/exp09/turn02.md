```python
from math import gcd, isqrt, prod
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from sympy import factorint, divisors, integer_nthroot

@lru_cache(None)
def fac(n):
    return tuple((int(p), int(e)) for p,e in factorint(n).items())

@lru_cache(None)
def sfdiv(n):
    out = [1]
    for p,_ in fac(n):
        out += [p*x for x in out]
    return tuple(out + [-x for x in out])

@lru_cache(None)
def local_data(p):
    # Finite congruence obstruction only; passing it never proves solubility.
    e = 10 if p == 2 else 6 if p == 3 else 4 if p <= 7 else 2
    m = p**e
    return (m, {x*x % m for x in range(m)},
            tuple((x*x % m, pow(x,4,m)) for x in range(m)),
            tuple((x*x % m, pow(x,4,m)) for x in range(0,m,p)))

def image_bound(A,B,bad):
    # Descent on y²=x(x²+Ax+B): x=b*(U/V)^2.
    allowed = []
    for b in sfdiv(abs(B)):
        c = B//b
        if b < 0 and c < 0 and (A <= 0 or A*A < 4*B):
            continue
        if b == 1 or (b*c > 0 and c > 0 and isqrt(c)**2 == c) or (c > 0 and isqrt(c)**2 == c):
            allowed.append(b)
            continue
        for ell in bad:
            n, sq, unitV, nonunitV = local_data(ell)
            if (not any((b*t+A*v+c) % n in sq for v,t in unitV)
                and not any((c*t+A*v+b) % n in sq for v,t in nonunitV)):
                break
        else:
            allowed.append(b)
    return tuple(allowed)

@lru_cache(None)
def two_descent(A,B):
    bad = [p for p,_ in fac(abs(2*B*(A*A-4*B)))]
    I = image_bound(A,B,bad)
    J = image_bound(-2*A,A*A-4*B,bad)
    assert len(I)*len(J) >= 4
    return len(I),len(J)

@lru_cache(None)
def torsion_candidates(a,b):
    # Nagell-Lutz on the *original* short equation. Once rank zero is
    # established, every point in this superset that solves E is integral torsion.
    delta = abs(4*a**3 + 27*b*b)
    yabs = [1]
    for t,e in fac(delta):
        yabs = [v*t**j for v in yabs for j in range(e//2+1)]
    points = set()
    for y in [0,*yabs]:
        if a == 0:
            t = y*y-b
            x,ok = integer_nthroot(abs(t),3)
            xx = [int(x) if t >= 0 else -int(x)] if ok else []
        elif y == 0:
            assert b == 0
            x = isqrt(abs(a))
            xx = [0,x,-x] if -a == x*x else [0]
        else:
            assert b == 0
            xx = [sign*int(x) for x in divisors(y*y) for sign in (-1,1)]
        for x in xx:
            if x**3+a*x+b == y*y:
                points.update(((x,y),(x,-y)))
    return tuple(sorted(points))

Hs = [h for h in range(2,101) if all(e==1 for _,e in fac(h))]
D3 = {h:min(1000,10**7//h**3) for h in Hs}
D4 = {h:{d for d in range(-31,32) if d and gcd(h,d)==1}
      for h in (2,3,5,7,10,13,17,29)}
D4[29].add(52)
families = {
    "quartic": [(h,d,0,-h*h*d,-h*h*d,0) for h in D4 for d in sorted(D4[h])],
    "Mordell-cube-d": [(h,t**3,3*h*t,3*(h*t)**2,0,-(h*t)**3)
                       for h,D in D3.items() for t in range(-10,11) if t and abs(t**3)<=D]
}
for label, curves in families.items():
    hist,zero,point_hist,matched = Counter(),[],Counter(),[]
    full = {}
    for h,d,A,B,a,b in curves:
        i,j = two_descent(A,B)
        hist[i*j] += 1
        # The exact product of the image orders is 4*2^rank.
        if i*j >= 8:
            continue
        pts = torsion_candidates(a,b)
        full[a,b] = pts
        zero.append((h,d))
        point_hist[len(pts)] += 1
        for X,Y in pts:
            if X <= 0 or Y <= 0 or X%h:
                continue
            if label == "quartic":
                z = isqrt(X//h)
                if z*z*h != X or z<2 or Y%(h*h*z):
                    continue
                mlo, mult, y = 1,4,Y//(h*h*z)
            else:
                z = X//h
                if z<4 or Y%(h*h):
                    continue
                mlo, mult, y = 2,3,Y//(h*h)
            for m in range(mlo,z.bit_length()):
                p,ok = integer_nthroot(z,m)
                if ok:
                    p,s=int(p),mult*m
                    T=h*y*y
                    assert p**s-T == d
                    F = fac(T)
                    q = prod(t**(e//s) for t,e in F)
                    k = T//q**s
                    if k>=2 and gcd(p,T)==1:
                        matched.append((h,d,p,s,q,k))
    digest=sha256(repr(sorted(full.items())).encode()).hexdigest()
    print(label, "signed pairs",len(curves),"descent product bounds",sorted(hist.items()))
    print("rank-zero pair count",len(zero),"distinct certified complete curves",len(full),
          "full affine list lengths per pair",sorted(point_hist.items()),
          "list SHA256",digest)
    print("first three complete examples",[(key,full[key]) for key in sorted(full)[:3]])
    print("all eligible positive projections from complete lists",matched,flush=True)
```


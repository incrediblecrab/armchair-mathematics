```python
from math import gcd, prod
from functools import lru_cache, reduce
from itertools import combinations
from collections import Counter
from sympy import factorint

def offsets(h):
    c = h[-1]
    return tuple(sorted((c+s*d)//2 for d in h for s in (-1,1)))

shapes = [h for c in range(3,57) for a,b in combinations(range(1+(c%2==0),c,2),2)
          for h in [(a,b,c)] if reduce(gcd,offsets(h)) == 1]

# Rank upper certificate by ordinary 2-isogeny descent. The two images
# consist of signed squarefree divisors d of B admitting
# w^2=d*u^4+A*u^2*v^2+(B/d)*v^4, with (u,v)=1.
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(k)) for p,k in factorint(n).items())

@lru_cache(None)
def sqset(m):
    return {i*i%m for i in range(m)}

def possible(A,B,d,primes):
    e = B//d
    for m in (256,81,125):
        p = {256:2,81:3,125:5}[m]
        if p not in primes:
            continue
        sq = sqset(m)
        if not (any(((d*x*x+A)*x*x+e)%m in sq for x in range(m))
                or any(((e*x*x+A)*x*x+d)%m in sq for x in range(0,m,p))):
            return False
    for p in primes:
        if p == 2:
            continue
        sq = sqset(p)
        def chart(d,e,ns):
            for n in ns:
                t = n*n
                f = (d*t+A)*t+e
                if f%p:
                    if f%p in sq:
                        return True
                elif f%(p*p)==0 or (2*n*(2*d*t+A))%p:
                    return True
            return False
        if not (chart(d,e,range(p)) or chart(e,d,(0,))):
            return False
    return True

def candidates(A,B,positive,primes):
    ds = [1]
    for p,k in fac(abs(B)):
        ds += [p*x for x in ds]
    if not positive:
        ds += [-x for x in ds]
    return sorted(d for d in ds if possible(A,B,d,primes))

def descend(roots):
    rr = sorted(roots)
    t = prod(p**(k//2) for p,k in fac(gcd(rr[1]-rr[0],rr[2]-rr[0])))
    r = [(x-rr[0])//(t*t) for x in rr]
    best = None
    for j in (0,1,2):
        v,w = [r[j]-x for i,x in enumerate(r) if i!=j]
        A,B = v+w,v*w
        B2 = (v-w)**2
        ps = tuple(sorted({2} | {p for p,k in fac(abs(B)*B2)}))
        l = candidates(A,B,j==0,ps)
        m = candidates(-2*A,B2,B<0,ps)
        rec = (len(l)*len(m),j,A,B,l,m)
        if best is None or rec[0]<best[0]:
            best=rec
        if rec[0]==4:
            break
    return best

# On the second quotient R=(0,D) is in 2E(Q) since each
# 0-f_i=(d_j*d_k)^2. By Mazur, if R is torsion it has order 3
# or 4: a curve with full rational 2-torsion has torsion 2 x 2m,
# 1<=m<=4, and R is neither the identity nor of order 2.
stat = Counter()
cert = {}
exceptions = []
for h in shapes:
    e = tuple(d*d for d in h)
    D = prod(e)
    f = tuple(-D//v for v in e)
    # x(2R)=(sum(e)/2)^2-sum(-f_i).
    fourx = sum(e)**2 + 4*sum(f)
    order = 3 if fourx==0 else 4 if fourx in [4*x for x in f] else 0
    assert (order==3)==(h[0]+h[1]==h[2])
    assert (order==4)==(e[0]+e[1]==e[2])
    if not order:
        stat["R certified infinite"] += 1
        continue
    rec = descend(f)
    stat[(order,rec[0])] += 1
    if rec[0]==4:
        cert[h]=rec
    else:
        exceptions.append((h,order,rec[0]))
print("primitive symmetric shapes",len(shapes))
print("second-quotient results (order of R, image-size product upper bound):",dict(stat))
print("second-quotient rank-zero shapes, grouped by c:",
      {c:[h[:2] for h in cert if h[2]==c] for c in sorted({h[2] for h in cert})})
print("first three rank-zero certificates (product, root index, A,B, images):",list(cert.items())[:3])
print("exceptional shapes not certified rank zero here:",exceptions)
```

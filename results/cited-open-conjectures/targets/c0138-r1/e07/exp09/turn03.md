```python
from math import gcd, isqrt, prod
from collections import defaultdict, Counter
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from functools import lru_cache
from hashlib import sha256
import numpy as np
from sympy import factorint, integer_nthroot, primerange

# Independent rank-zero certificate for Mordell curves WITHOUT rational
# 2-torsion. Modularity gives, for the actual conductor N and some w in {+1,-1},
# L(E,1) = S(2/sqrt(N)) + w*S(1/(2*sqrt(N))),
# S(t) = sum a_n exp(-2*pi*n*t)/n. Exclude zero for BOTH signs at EVERY
# possible conductor. Analytic rank zero implies algebraic rank zero.
CAP = 600000
W, F = 1 << 42, 1 << 80
pi0 = D("3.14159265358979323846264338327950288419716939937510")
pi1 = D("3.14159265358979323846264338327950288419716939937511")

@lru_cache(None)
def fac(n):
    return tuple((int(p), int(e)) for p,e in factorint(n).items())

@lru_cache(None)
def weights(N, fast):
    # q0/F <= exp(-2*pi*t) <= q1/F. Decimal sqrt and exp are
    # correctly rounded; next_minus/plus enclose their exact results.
    with localcontext() as c:
        c.prec = 70
        root = D(N).sqrt()
        c.rounding = ROUND_FLOOR
        h0 = (4 if fast else 1)*pi0/root.next_plus()
        c.rounding = ROUND_CEILING
        h1 = (4 if fast else 1)*pi1/root.next_minus()
        c.rounding = ROUND_FLOOR
        q0 = int(((-h1).exp().next_minus()*F).to_integral_value(rounding=ROUND_FLOOR))
        c.rounding = ROUND_CEILING
        q1 = int(((-h0).exp().next_plus()*F).to_integral_value(rounding=ROUND_CEILING))
    assert 0 < q0 <= q1 < F and q1-q0 <= 3
    L = (3 if fast else 12)*(1+isqrt(N))
    v = F
    weights = []
    for n in range(1,L+1):
        v = (v*q0)//F
        weights.append((W*v)//(F*n))
    # v/F underestimates q^L by <= 4L/F. Each scaled weight errs
    # by <2. Hasse and the Euler factors give |a_n| <= tau(n)*sqrt(n) <= 2n.
    err = 2*L*(L+1) + 1 + (2*W*(v+4*L))//(F-q1)
    assert 2*L*W + err < 2**63
    return np.array(weights,dtype=np.int64),err

LMAX = 12*(1+isqrt(CAP))
primes = list(primerange(2,LMAX+1))
spf = list(range(LMAX+1))
for p in primes:
    for n in range(p*p,LMAX+1,p):
        if spf[n] == n:
            spf[n] = p

@lru_cache(None)
def residue_arrays(p):
    x = np.arange(p,dtype=np.int64)
    chars = np.full(p,-1,dtype=np.int8)
    chars[x*x%p] = 1
    chars[0] = 0
    return x**3%p,chars

trace_cache = {}
def ap(b,p):
    if p == 2 or p == 3 or b%p == 0 or p%3 == 2:
        return 0
    key = p,pow(b%p,(p-1)//6,p)
    if key not in trace_cache:
        x3,ch = residue_arrays(p)
        trace_cache[key] = -int(ch[(x3+b%p)%p].sum())
    return trace_cache[key]

def coefficients(b,L):
    out = [0,1]+[0]*(L-1)
    traces = {}
    for n in range(2,L+1):
        p = spf[n]
        if n == p:
            traces[p] = out[n] = ap(b,p)
        else:
            t = n//p
            out[n] = traces[p]*out[t]
            if t%p==0 and p>3 and b%p:
                out[n] -= p*out[t//p]
    return np.array(out[1:],dtype=np.int64)

@lru_cache(None)
def torsion(b):
    # Nagell-Lutz on y²=x³+b, with rank already known to be zero.
    ys = [1]
    for p,e in fac(27*b*b):
        ys = [y*p**j for y in ys for j in range(e//2+1)]
    pts = set()
    for y in [0,*ys]:
        t = y*y-b
        x,ok = integer_nthroot(abs(t),3)
        if ok:
            x = int(x) if t>=0 else -int(x)
            pts.update(((x,y),(x,-y)))
    return tuple(sorted(pts))

families = defaultdict(list)
for h in range(2,101):
    if any(e>1 for _,e in fac(h)):
        continue
    bound = min(1000,10**7//h**3)
    for d in range(-bound,bound+1):
        if not d or integer_nthroot(abs(d),3)[1]:
            continue
        B = -h**3*d
        u = prod(p**(e//6) for p,e in fac(abs(B)))
        b = B//u**6
        families[b].append((h,d,u))

certified, full, lengths, stats, eligible = {}, {}, Counter(), Counter(), []
best_margin, margin_data = None,None
for b,entries in families.items():
    f = dict(fac(abs(b)))
    v2, v3 = 4+2*f.get(2,0), 3+2*f.get(3,0)
    # v_p(Delta)<12 ensures minimality at 2,3. At p>=5 the
    # sixth-power-free model is minimal and bad reduction is additive tame.
    if max(v2,v3)>=12:
        continue
    tame = prod(p*p for p in f if p>=5)
    Ns = sorted(tame*2**i*3**j for i in range(1,1+min(8,v2))
                for j in range(1,1+min(5,v3)))
    # Ogg's formula and the universal conductor exponent bounds at 2,3
    # ensure the genuine conductor is on this list. At both primes the
    # minimal cubic is cuspidal, so its bad-prime Euler trace vanishes.
    if Ns[-1]>CAP:
        continue
    stats["normalized models tried"]+=1
    stats["signed pairs tried"]+=len(entries)
    a = coefficients(b,12*(1+isqrt(Ns[-1])))
    slack = None
    for N in Ns:
        vals,errs = [],[]
        for fast in (True,False):
            vec,e = weights(N,fast)
            vals.append(int(vec @ a[:len(vec)]))
            errs.append(e)
        gap = abs(abs(vals[0])-abs(vals[1]))-sum(errs)
        if gap<=0:
            break
        slack = gap if slack is None else min(slack,gap)
    else:
        certified[b] = torsion(b)
        if best_margin is None or slack<best_margin:
            best_margin,margin_data=slack,(b,Ns[-1])
        for h,d,u in entries:
            B=-h**3*d
            pts=tuple(sorted((u*u*x,u**3*y) for x,y in certified[b]))
            full[B]=pts
            lengths[len(pts)]+=1
            for X,Y in pts:
                assert Y**2==X**3+B
                if X<4*h or Y<=0 or X%h or Y%(h*h):
                    continue
                z,y=X//h,Y//(h*h)
                for r in range(2,z.bit_length()):
                    p,ok=integer_nthroot(z,r)
                    if not ok:
                        continue
                    p,s=int(p),3*r
                    T=h*y*y
                    assert p**s-T==d
                    q=prod(l**(e//s) for l,e in fac(T))
                    k=T//q**s
                    if k>=2 and gcd(p,T)==1:
                        eligible.append((h,d,p,s,q,k))
print("Noncube-d analytic experiment:",dict(stats))
print("Certified rank-zero normalized models",len(certified),
      "distinct original complete curves",len(full),
      "signed pairs",sum(lengths.values()),"list lengths per pair",sorted(lengths.items()))
print("Smallest strict exclusion margin in units 2^-42",best_margin,margin_data)
print("Complete original lists SHA256",sha256(repr(sorted(full.items())).encode()).hexdigest())
print("Example nonempty complete lists",[(b,pts) for b,pts in sorted(full.items()) if pts][:4])
print("Eligible projected presentations",eligible)
```

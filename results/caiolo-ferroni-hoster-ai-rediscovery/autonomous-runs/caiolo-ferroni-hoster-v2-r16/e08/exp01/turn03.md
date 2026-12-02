```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from math import lcm
from itertools import product

@cache
def cut_coeffs(r):
    coeff = {}
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        j = S.bit_count()
        T = S
        while True:
            coeff.setdefault(T, [0]*((r-1)//2+1))[j] += (-1)**(j-T.bit_count())
            if not T:
                break
            T = (T-1) & S
    return coeff

def multi(P, factor):
    a,b,c = factor
    R = defaultdict(int)
    for (i,j),v in P.items():
        R[i,j] += c*v
        if a:
            R[i+1,j] += a*v
        if b:
            R[i,j+1] += b*v
    return R

@cache
def coeff_certificate(r,p):
    # Positive common denominator for the single-flag gamma polynomial
    # (without prod(a_i)); variables u=a_p-1, v=a_r-1. Index p is one-based.
    coeff = cut_coeffs(r)
    den = {}
    allfac = Counter()
    K = 1
    for T in coeff:
        lo = 1
        const = 1
        f = Counter()
        for i in range(1,r+1):
            if i>=2 and T & (1 << (i-2)):
                lo = i
            fac = (int(lo<=p<=i),int(i==r),i-lo+1)
            if fac[0] or fac[1]:
                f[fac] += 1
            else:
                const *= fac[2]
        K = lcm(K,const)
        allfac |= f
        den[T] = const,f
    out = defaultdict(lambda: [0]*((r-1)//2+1))
    for T,(const,f) in den.items():
        P = {(0,0): K//const}
        for fac in (allfac-f).elements():
            P = multi(P,fac)
        for ij,v in P.items():
            for j,h in enumerate(coeff[T]):
                out[ij][j] += h*v
    return {ij:tuple(g) for ij,g in out.items() if any(g)}

def evalsign(g,a,b):
    v = sum(k*(-a)**i*b**(len(g)-1-i) for i,k in enumerate(g))
    return (v>0)-(v<0)

for r in (5,7,8):
    raw = [(p,ij,g) for p in range(2,r) for ij,g in coeff_certificate(r,p).items()]
    print("r",r,"coefficient polynomials",len(raw),"min gamma entry",
          min(min(g) for p,ij,g in raw))
    levels = sorted({Q(a,b) for a,b in product(range(1,33),range(1,65)) if a<=8*b})
    for start in range(2,r):
        rows = [g for p,ij,g in raw if p>=start]
        ranges = []
        last = 0
        for z in levels:
            a,b = z.as_integer_ratio()
            signs = {evalsign(g,a,b) for g in rows}
            sig = 1 if -1 not in signs else -1 if 1 not in signs else 0
            if sig and sig==last:
                ranges[-1][2] = z
            elif sig:
                ranges.append([sig,z,z])
            last = sig
        print("first allowed jump >=",start, "coefficientwise intervals sampled for G(-s):",
              [(s,str(lo),str(hi)) for s,lo,hi in ranges],flush=True)
    for z in (Q(1,4),) if r==5 else ((Q(1,16),Q(2,3)) if r==7 else (Q(1,32),Q(1,4))):
        for p in range(2,r):
            P = coeff_certificate(r,p)
            signs = Counter(evalsign(g,*z.as_integer_ratio()) for g in P.values())
            print("s",str(z),"jump",p,"signs",dict(signs),
                  "constant-term sign",evalsign(P[0,0],*z.as_integer_ratio()))
```

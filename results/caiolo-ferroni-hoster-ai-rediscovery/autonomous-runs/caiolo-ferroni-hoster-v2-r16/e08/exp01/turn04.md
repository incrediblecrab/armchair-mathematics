```python
from math import comb, lcm, gcd
from functools import cache
from fractions import Fraction as Q
from collections import Counter, defaultdict

@cache
def cuts(r):
    out = {}
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        j = S.bit_count()
        T = S
        while True:
            out.setdefault(T, [0]*((r-1)//2+1))[j] += (-1)**(j-T.bit_count())
            if not T:
                break
            T = (T-1) & S
    return out

@cache
def profile(r,p,T):
    # Increments are 1 except at p and r where they are 1+u and 1+v.
    lo, K, f = 1, 1, Counter()
    for i in range(1,r+1):
        if i >= 2 and (T >> (i-2)) & 1:
            lo = i
        a,b,k = int(lo<=p<=i),int(i==r),i-lo+1
        if a or b:
            f[a,b,k] += 1
        else:
            K *= k
    return K,f

def multiply(P,fac):
    a,b,k = fac
    R = defaultdict(int)
    for (i,j),v in P.items():
        R[i,j] += k*v
        if a:
            R[i+1,j] += v
        if b:
            R[i,j+1] += v
    return R

def hyperplane_gamma(r,c):
    # H = U_{c,s} + B_{r-1-c}. Interleave the c internal labels and
    # r-1-c singleton labels. Exactly binom(p-1,c-1) interleavings
    # place the last internal label at p. The omitted flag multiplicity
    # and numerator (1+u)(1+v) are positive and independent of p.
    K, f = 1,Counter()
    for p in range(c,r):
        for T in cuts(r):
            k,q = profile(r,p,T)
            K = lcm(K,k)
            f |= q
    rows = defaultdict(lambda: [0]*((r-1)//2+1))
    for p in range(c,r):
        for T,g in cuts(r).items():
            k,q = profile(r,p,T)
            P = {(0,0):(K//k)*comb(p-1,c-1)}
            for fac in (f-q).elements():
                P = multiply(P,fac)
            for ij,z in P.items():
                for j,h in enumerate(g):
                    rows[ij][j] += z*h
    return {ij:tuple(g) for ij,g in rows.items() if any(g)}

def normalize(g):
    k = gcd(*g)
    return tuple(a//k for a in g)

def signs(rows,z):
    a,b = z.as_integer_ratio()
    ev = [(-a)**i*b**(len(rows[0])-1-i) for i in range(len(rows[0]))]
    vals = [sum(x*y for x,y in zip(g,ev)) for g in rows]
    return (min(vals)>0)-(max(vals)<0) if 0 not in vals else (
        1 if min(vals)>=0 and max(vals)>0 else -1 if max(vals)<=0 and min(vals)<0 else 0)

def evaluate(g,z):
    ans = 0
    for v in reversed(g):
        ans = ans*(-z)+v
    return ans

for r in (5,7,8):
    polys = {c:hyperplane_gamma(r,c) for c in range(2,r)}
    data = list({normalize(g) for P in polys.values() for g in P.values()})
    print("r",r,"coefficient polynomials by hyperplane type",
          {c:len(P) for c,P in polys.items()},"distinct normalized",len(data),flush=True)
    levels = sorted({Q(a,b) for a in range(1,51) for b in range(1,101) if a <= 8*b})
    intervals = []
    prev = 0
    for z in levels:
        sig = signs(data,z)
        if sig and sig == prev:
            intervals[-1][2] = z
        elif sig:
            intervals.append([sig,z,z])
        prev = sig
    print("common weak coefficient signs at sampled rational s, G(-s):",
          [(sig,str(lo),str(hi)) for sig,lo,hi in intervals],flush=True)
    sample = {5:["1/4","1/2","2/3"],7:["1/24","1/20","1/16","2/3"],
              8:["1/56","1/48","1/40","1/32","1/4","1/3","4"]}[r]
    for s in map(Q,sample):
        print("s",s,"counts (negative,zero,positive) and constant sign per cap",
              {c:(tuple(sum((v>0)-(v<0)==sg for v in
                            [evaluate(g,s) for g in P.values()]) for sg in (-1,0,1)),
                  (evaluate(P[0,0],s)>0)-(evaluate(P[0,0],s)<0)) for c,P in polys.items()},
              flush=True)
```

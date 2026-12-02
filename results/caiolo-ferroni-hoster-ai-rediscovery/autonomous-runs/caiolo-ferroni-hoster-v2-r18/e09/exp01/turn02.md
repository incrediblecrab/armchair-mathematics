```python
from functools import cache
from math import comb
from fractions import Fraction
from sympy import QQ
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
q, m = u + 2, v + 1
zero, one = R.zero, R.one
w = (0, 1, 1, 2, 2, 3)
s = (zero, one, zero, one, q + 1, q**3 + 1)
types = sorted((d, h) for h in range(6) for d in range(2*w[h], 4+w[h]))
top = len(types) - 1

@cache
def gauss(n, k, degree):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gauss(n-1, k-1, degree) + q**(degree*k)*gauss(n-1, k, degree)

def cores(h, g):
    if g == 0 or g == h:
        return one
    if w[g] >= w[h]:
        return zero
    if h in (3, 4):
        return s[h] if g == 1 else q*q + 1 - s[h]
    assert h == 5
    return s[h] if g in (1, 3) else q**4 + q*q + 1 - s[h]

# Factor the label-choice counts for ONE label per support, directly in Q[q].
# In a choice that leaves the rational core unchanged, supports are distinct:
# two generic points on one support span that entire rational line. Therefore
# the general-m core-preserving count in degree a is exactly m^a times this one.
V, S = {}, {}
for i, (d, h) in enumerate(types):
    totals = [zero for _ in range(d+1)]
    for j in range(i, -1, -1):
        e, g = types[j]
        c = cores(h, g)
        if not c:
            continue
        N = c*sum(((-1)**k*q**(k*(k-1))*gauss(w[h]-w[g], k, 2)
                   *gauss(d-2*(w[g]+k), e-2*(w[g]+k), 1)
                   for k in range(w[h]-w[g]+1)), zero)
        if not N:
            continue
        totals[e] += N
        if i == j:
            V[i,j] = S[i,j] = {0: one}
            continue
        b = one
        p = [N]
        for a in range(1, 6):
            b = b*(s[h]-s[g]-a+1)/a
            p.append(N*b)
        for l in range(j+1, i):
            for a, first in V.get((i,l), {}).items():
                for b, second in S.get((l,j), {}).items():
                    if a+b <= 5:
                        p[a+b] -= first*second
        V[i,j] = {a:z for a,z in enumerate(p) if z and a < d-e}
        S[i,j] = {a:z for a,z in enumerate(p) if z and a >= d-e}
    assert totals == [gauss(d,e,1) for e in range(d+1)]

# Invert T at three x-values, and independently accumulate the rank-selected
# flag vector. Both calculations now retain q AND m as formal indeterminates.
xs = (0, 1, -2)
F, flags = {}, {}
for r in range(7):
    for i, (d,h) in enumerate(types):
        b = r-d
        if b < 0 or (r == 6 and i != top):
            continue
        key = (i,b)
        if not r:
            F[key] = (one,one,one)
            flags[key] = {0:one}
            continue
        lower = {}
        for j in range(i+1):
            for a,z in V.get((i,j), {}).items():
                weight = z*m**a
                for t in range(b+1):
                    k = (j,a+t)
                    if k != key:
                        lower[k] = lower.get(k,zero) + weight*comb(b,t)
        f = [zero,zero,zero]
        correction = [zero,zero,zero]
        ff = {0:one}
        for k,z in lower.items():
            rr = types[k[0]][0] + k[1]
            gap = r-rr
            assert gap > 0
            for n,x in enumerate(xs):
                y = z*F[k][n]
                f[n] -= (-1)**gap*sum(x**j for j in range(gap+1))*y
                if r == 6:
                    correction[n] += (-x)**gap*y
            if rr:
                for mask,y in flags[k].items():
                    t = mask | (1 << (rr-1))
                    ff[t] = ff.get(t,zero) + z*y
        F[key], flags[key] = f,ff
        if r == 6:
            H0,H1,Hm2 = [a+b for a,b in zip(f,correction)]
            A = H0
            U = (H1-32*A)/2
            B = (2*U+(Hm2+A)/2)/9
            C = U-4*B
            gg = [zero,zero,zero]
            for miss in range(16):
                if miss & (miss << 1):
                    continue
                mask = 31 ^ miss
                gg[miss.bit_count()] += sum(
                    (y*(-1)**(mask.bit_count()-sub.bit_count())
                     for sub,y in ff.items() if sub & mask == sub), zero)
            assert gg == [A,B,C]

D = B**2-4*A*C
def origin(p):
    return p.get((0,0),0)
def fraction(n,d):
    return Fraction(str(n))/Fraction(str(d))
assert tuple(map(origin,(A,B,C,D))) == (438674,6183982,7103118,25777820634196)

def summary(p):
    vals = list(p.values())
    return (len(vals),sum(z<0 for z in vals),str(origin(p)),
            max((i for i,j in p), default=-1),max((j for i,j in p), default=-1))

print("All-q,m formal flat inversion == formal rank-selected flags.")
print("Summary: (nonzero coefficients, negative coefficients, origin, q-degree, m-degree)")
ratio = fraction(origin(D),origin(B)**2)
tests = {"A":A,"B":B,"C":C,"D":D,"4D-B²":4*D-B**2,
         "sharp lower gap":ratio.denominator*D-ratio.numerator*B**2,
         "126/169 upper gap":126*B**2-169*D,
         "m derivative numerator":D.diff(v)*B-2*D*B.diff(v)}
@cache
def basis(n,k):
    if n==0:
        return int(k==0)
    if k<=0 or k>n:
        return 0
    return k*(basis(n-1,k)+basis(n-1,k-1))
def newton(p):
    out={}
    for (i,j),c in p.items():
        for a in range(i+1):
            t=c*basis(i,a)
            if t:
                for b in range(j+1):
                    if basis(j,b):
                        out[a,b]=out.get((a,b),0)+t*basis(j,b)
    return {k:z for k,z in out.items() if z}
for name,p in tests.items():
    data=summary(p)
    print(name,data)
    if data[1] and name!="m derivative numerator":
        z = newton(p)
        print("  integer Newton basis:",len(z),"nonzero;",sum(x<0 for x in z.values()),"negative")
print("proposed sharp lower ratio",ratio)
lead = lambda p,j: R.from_dict({(a,0):z for (a,b),z in p.items() if b==j})
L = lead(A,5)
print("leading m^5 A positive for q>=2:",bool(L) and all(z>0 for z in L.values()) and origin(L)>0)
print("leading m^5 triple = L*(1,26,43):",lead(B,5)==26*L and lead(C,5)==43*L)
```

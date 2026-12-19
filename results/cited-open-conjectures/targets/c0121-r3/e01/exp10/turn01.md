```python
from math import comb
from fractions import Fraction
from itertools import groupby

# Pack the six Laurent exponents, x6 least significant. For powers <= 8
# every exponent has absolute value <= 24, so balanced decoding is unique.
R = 128
X = [R**i for i in reversed(range(6))]
x1,x2,x3,x4,x5,x6 = X
def shift(P, k):
    return [t+k for t in P]

# Ptolemy in the given nonagon, with boundary edges equal to 1.
p48 = shift([x3+x6, x4], -x5)
p28 = shift(shift(p48, x1) + [x2], -x3)
p18 = shift(p28 + [0], -x1)
p38 = shift(p28 + p48, -x2)
p05 = shift([x3,x5], -x4)
p25 = shift([x1] + shift(p05,x2), -x3)
p35 = shift([0] + p25, -x2)

def mul(P,F):
    T = {}
    for s in F:
        for k,v in P.items():
            t = k+s
            T[t] = T.get(t,0)+v
    return T

def unpack(k):
    z = []
    for _ in X:
        r = (k+R//2)%R-R//2
        z.append(r)
        k = (k-r)//R
    assert k == 0
    return tuple(reversed(z))

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def formula(a,b,c,alpha,q):
    i,j,k,l,m = alpha
    h3 = l+c
    h1,h2,h4 = j+h3,h3-a-i,m+h3
    if k != -b-h1+h2-h4:
        return 0
    d1,d2,d3,d4 = (r+q for r in (h1,h2,h3,h4))
    pref = binom(a,d1)*binom(c,d4)
    if not pref:
        return 0
    return pref*sum(binom(d1,u)*binom(d4,w)*binom(b,d3-u-w)*
                    binom(d3-u,d2)*binom(d3-w,q)
                    for u in range(min(d1,h3-h2)+1)
                    for w in range(min(d4,h3)+1))

def run(N):
    counts = [0,0,0]
    best = {}
    A = {0:1}
    for a in range(N+1):
        AB = A
        for b in range(N+1):
            P = AB
            for c in range(N+1):
                level = max(a,b,c)
                counts[0] += 1
                check = (a,b,c) in {(1,1,1),(2,3,2),(4,1,3)}
                for key, grp in groupby(sorted(P),key=lambda t:t//R):
                    counts[1] += 1
                    ks = list(grp)
                    L,H = ks[0]%R, ks[-1]%R
                    s = [P.get(key*R+q,0) for q in range(L,H+1)]
                    if check:
                        alpha = unpack(key*R)[:5]
                        assert all(P.get(key*R+q,0) == formula(a,b,c,alpha,q)
                                   for q in range(a+b+1)), (a,b,c,alpha,s)
                    gap = 0 in s
                    for q,(v,y,z) in enumerate(zip(s,s[1:],s[2:]),L+1):
                        counts[2] += 1
                        if gap or y*y < v*z:
                            print("HIT: powers, fixed exponents, first q, whole slice:",
                                  (a,b,c),unpack(key*R)[:5],L,s)
                            return
                        den,num = v*z,y*y
                        old = best.get(level)
                        if old is None or num*old[1]<old[0]*den:
                            best[level]=(num,den,(a,b,c),unpack(key*R)[:5],q,(v,y,z))
                if c<N:
                    P = mul(P,p35)
            if b<N:
                AB = mul(AB,p38)
        if a<N:
            A = mul(A,p18)
    print("No gap or negative determinant. Products, nonempty x6 slices, interior triples:",counts)
    print("Direct Ptolemy coefficients match the proposed sum on all slices of the three cross-check products.")
    for level in sorted(best):
        n,d,*data = best[level]
        print("max power",level,"minimum positive-triple ratio",Fraction(n,d),"witness",data)

run(8)
```

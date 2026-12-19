```python
from collections import defaultdict
from fractions import Fraction
from math import comb
import sympy as sp

# Check each cleared factor by Ptolemy before multiplying any powers.
a,b,c,d,e,f = sp.symbols("a b c d e f")
p03 = (1+a*b)/c
p02 = (1+p03)/b
p24 = (1+c)/b
p05 = (a*f+e)/d
p27 = (p02*d+e*p24)/a
p28, p35, p58, p25 = (p02+p27)/e, (p03+p05)/a, (p05+f)/e, (p02+p05*p24)/a
E,J,t = sp.symbols("E J t")
U,V = (a+d)*(1+a*b)+E, a+d+E
Q,R,H = d*(1+a*b)+E+a*J, d+E+a*J, E+(a+d)*J
for cleared, target in [
    (a*b*c*e*p28, U+t*V), (a*c*d*p35, Q),
    (d*e*p58, H/t), (a*b*c*d*p25, Q+t*R)
]:
    assert sp.cancel(cleared.subs({c:t,e:E/t,f:J/t}, simultaneous=True)-target) == 0
print("Four Ptolemy identities verified with J independent.", flush=True)

# Encode (a,b,d,E,J) exponents in radix 128 and each complete t-row
# as an integer in radix T. Even the sum of ALL coefficients is < T.
A,B,D,I,Jj = (128**u for u in range(5))
bits = (8*4**30*3**6*7**9).bit_length()
T = 1 << bits
mask = T-1
q = [(D,1),(A+B+D,1),(I,1),(A+Jj,1)]
hh = [(I,1),(A+Jj,1),(D+Jj,1)]
qr = [(D,1+T),(A+B+D,1),(I,1+T),(A+Jj,1+T)]
uv = {A:1+T,D:1+T,I:1+T,2*A+B:1,A+B+D:1}

def mul(P, terms):
    out = defaultdict(int)
    for shift, w in terms:
        if w == 1:
            for x, v in P.items():
                out[x+shift] += v
        else:
            for x, v in P.items():
                out[x+shift] += w*v
    return out

def scan(P, m, k, s):
    assert sum(P.values()) == (5+3*T)*4**m*3**k*(4+3*T)**s
    n = s+1
    key = (1+m+k+s)*I
    assert P[key] == (1+T)**n
    triples = neg = gaps = below_newton = 0
    best_num = best_den = None
    worst = None
    for x, row in P.items():
        L = row & mask
        row >>= bits
        M = row & mask
        row >>= bits
        h = 1
        while row:
            R = row & mask
            if L and R:
                triples += 1
                num, den = M*M, L*R
                gaps += M == 0
                neg += num < den
                below_newton += num*h*(n-h) < den*(h+1)*(n-h+1)
                if best_num is None or num*best_den < best_num*den:
                    best_num, best_den = num, den
                    aa,bb,dd,i,j = ((x//v)%128 for v in (A,B,D,I,Jj))
                    center = (aa-1-m-s, bb-1-s, h+i+j-k-1-m-s,
                              dd-m-k-s, i-1-k, j)
                    worst = (center, (L,M,R))
            L,M = M,R
            row >>= bits
            h += 1
    print((m,k,s), "rows",len(P),"endpoint_triples",triples,
          "gaps",gaps,"negative",neg,"below_Newton",below_newton,
          "min_ratio",Fraction(best_num,best_den),"attained_at",worst,flush=True)

for m in (24,30):
    base = uv
    for _ in range(m):
        base = mul(base,q)
    for k in range(1,7):
        base = mul(base,hh)
        if k not in (1,6):
            continue
        P = base
        for s in range(1,10):
            P = mul(P,qr)
            if s in (2,5,9):
                scan(P,m,k,s)
```

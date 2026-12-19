```python
from fractions import Fraction
from math import factorial, lcm, prod
from operator import mul
from sympy import integer_nthroot
import sys
sys.set_int_max_str_digits(0)

R = K = 56
Q = lcm(*range(1, 2*R-1))
fac = [factorial(i) for i in range(2*R+1)]
H = [Fraction(0)]
for i in range(1, 2*R+1):
    H.append(H[-1] + Fraction(1, i))
Qpow = [Q**k for k in range(K+1)]
families = {0: [], 1: [], 2: []}

# Store D_{h,s}(Q*z)/D_{h,s}(0) through degree K.
# At rank one this is f_s(Q*z)/s!, directly from (8.1).
prev = []
for n in range(2*R-1):
    p = [1] + [0]*K
    for j in range(1, n+1):
        w = (n+1-j)*(Q//j)
        for k in range(min(j,K), 0, -1):
            p[k] += w*p[k-1]
    prev.append(p)
old = [[1]+[0]*K] * (2*R+1)

for h in range(2, R+1):
    cur = []
    for s in range(2*(R-h)+1):
        a,b,c = prev[s:s+3]
        e = old[s+2]
        p = [1]
        for k in range(1,K+1):
            ac = sum(map(mul, a, c[k::-1]))
            bb = 2*sum(map(mul, b[:(k+1)//2], b[k::-1]))
            if k % 2 == 0:
                bb += b[k//2]**2
            # Desnanot-Jacobi after dividing out the factorial constants.
            u, rem = divmod((s+h)*ac - (s+1)*bb, h-1)
            assert rem == 0
            p.append(u - sum(map(mul, p, e[k:0:-1])))
        cur.append(p)
        if h < 3 or s not in (0,h,h*h):
            continue
        q = 0 if s == 0 else (1 if s == h else 2)
        d0 = prod(fac[j]*fac[s+j] for j in range(h))
        d = []
        for k in range(h+1):
            v, rem = divmod(d0*p[k], Qpow[k])
            assert rem == 0
            if v < 0:
                print("COUNTEREXAMPLE r,s,I,J,S,k,d_k =", h,s,list(range(h)),
                      list(range(s,s+h)),h*(s+h-1),k,v, flush=True)
                raise SystemExit
            d.append(v)
        L = h*(h+s)
        assert Fraction(d[1],d0) == L*(H[s+h]-1) + h*(h-1)//2
        if (h,s) == (6,0):
            assert d[6] == 33208564045662720
        # Exact floors: adjacent coefficient ratio, and the per-degree
        # factor relative to the exponential having the same d0 and d1.
        adj = 10**6*d[h]//d[h-1]
        eff = int(integer_nthroot(10**(6*h)*fac[h]*p[h]//p[1]**h,h)[0])
        families[q].append((h,len(d),sum(x>0 for x in d),
                            sum(x<y for x,y in zip(d,d[1:])),adj,eff))
        if h in (8,16,24,32,40,48,56) or (q==2 and h==9):
            print("r,s =",h,s,"floor(10^6 d_r/d_(r-1)) =",adj,
                  "floor(10^6 (r! d_r d0^(r-1)/d1^r)^(1/r)) =",eff,flush=True)
    old,prev = prev,cur

for q, rows in families.items():
    print("q =",q,"r range =", (rows[0][0],rows[-1][0]),
          "coefficients, strictly positive, strict rises =",
          tuple(sum(x[j] for x in rows) for j in (1,2,3)),
          "last two ratio floors =",rows[-1][-2:],flush=True)
```

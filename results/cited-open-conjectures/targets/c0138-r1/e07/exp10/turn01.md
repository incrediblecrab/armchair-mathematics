```python
from decimal import Decimal, getcontext
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd

getcontext().prec = 85
D = 10**55

@lru_cache(None)
def log_bounds(n):
    x = Decimal(n).ln()  # correctly rounded, ROUND_HALF_EVEN
    return (int(x.next_minus().scaleb(55).to_integral_value(rounding="ROUND_FLOOR")),
            int(x.next_plus().scaleb(55).to_integral_value(rounding="ROUND_CEILING")))

def rounded(B, n, den=1):
    a, b = log_bounds(n)
    c, d = log_bounds(den)
    lo = (2*B*(a-d) + D)//(2*D)
    hi = (2*B*(b-c) + D)//(2*D)
    assert lo == hi
    return lo

def quick_bounds(n):
    h = max(0, n.bit_length()-10)
    t = n >> h
    return (log_bounds(t)[0] + h*log_bounds(2)[0],
            log_bounds(t + int((t << h) != n))[1] + h*log_bounds(2)[1])

for H in (12, 24):
    E = 3*H+1
    bases = hits = convs = wins = 0
    by_q = [0]*33
    best_R = (0, 1)
    gain_lo, gain_hi = (0, 1), (0, 1)
    gain_rec = None
    for u, v in combinations((2, 3, 5, 7), 2):
        up = [u**i for i in range(2*H)]
        vp = [v**j for j in range(2*H)]
        for q in range(2, 33):
            B = q**(H//3)
            U, V = rounded(B, u), rounded(B, v)
            for p in range(q+1, min(q**3, u*v*q)):
                if gcd(p, u*v*q) != 1:
                    continue
                bases += 1
                L = rounded(B, p, q)
                b = pow(p, -1, q)
                a = (p*b-1)//q
                for s in range(H, 2*H):
                    A, Q = p**s, q**s
                    # Farey-parent mediants delimit the union of the two CF cylinders.
                    k_lo = (p+a)**s//(q+b)**s + 1
                    k_hi = ((2*p-a)**s-1)//(2*q-b)**s
                    for i in range(1, s):
                        x = s*L-i*U
                        j0 = max(1, (x-E+V-1)//V)
                        j1 = min(s-1, (x+E)//V)
                        for j in range(j0, j1+1):
                            k = up[i]*vp[j]
                            T = k*Q
                            d = A-T
                            M = min(A, T)
                            P = abs(d)*p*k*q
                            N2, P3 = M*M, P**3
                            conv = k_lo <= k <= k_hi
                            hits += 1
                            by_q[q] += 1
                            convs += conv
                            wins += N2 > P3
                            rec = (u,v,q,p,s,i,j,k,d,M,P,conv)
                            if N2*best_R[1] > P3*best_R[0]:
                                best_R, R_rec = (N2,P3), rec
                            # Compare gains, not just R: their orderings can differ.
                            um, lp = quick_bounds(M)[1], quick_bounds(P)[0]
                            if um*gain_lo[1] >= lp*gain_lo[0]:
                                ml,mh = log_bounds(M)
                                pl,ph = log_bounds(P)
                                if ml*gain_hi[1] > ph*gain_hi[0]:
                                    gain_lo, gain_hi = (ml,ph),(mh,pl)
                                    gain_rec = rec
                                elif mh*gain_lo[1] >= pl*gain_lo[0]:
                                    assert gain_rec is not None and (M,P) == gain_rec[9:11]
    print("H,bases,lattice_hits,convergents,wins:", H,bases,hits,convs,wins)
    print("hits by q=2..32:", by_q[2:])
    print("record format: u,v,q,p,s,i,j,k,d,M,P,is_convergent")
    print("max R:", Fraction(*best_R), R_rec)
    print("max log(M)/log(P):", gain_rec, flush=True)
```

```python
from decimal import Decimal, localcontext
from math import gcd, isqrt

LIMIT = 10**60
CUTS = (10**7, 10**12, 10**30, 10**60)
SQ64 = {i*i % 64 for i in range(64)}

def parts(n, m):
    q = m*m - 2*n*n
    h = 4*m*n
    return q, q*q + h*h, h*(m*m + 2*n*n)

def Fnum(a, b, n, m):
    _, A, B = parts(n, m)
    return b*A - a*B

def certified_prefix(a, b, k):
    prec = 155
    while True:
        with localcontext() as ctx:
            ctx.prec = prec
            z = Decimal(2).sqrt()
            r = ((a + b*z) / Decimal(k).sqrt()).sqrt()
            tau = (r-1) / (z*(r+1))
            u, v = tau.as_integer_ratio()
        i, j, n, m = 0, 1, 1, 0
        prefix = []
        while v:
            digit, rem = divmod(u, v)
            u, v = v, rem
            i, n = n, digit*n+i
            j, m = m, digit*m+j
            if m > LIMIT:
                # The endpoints of the CF cylinder for this entire prefix.
                s, t = n+i, m+j
                if (m*m > 2*n*n and t*t > 2*s*s
                        and Fnum(a,b,n,m)*Fnum(a,b,s,t) < 0):
                    return prefix, prec
                break
            prefix.append((n,m))
        prec *= 2

def floor_log2_ratio(N, D):
    e = N.bit_length()-D.bit_length()
    if (N < D << e) if e >= 0 else (N << -e < D):
        e -= 1
    return e

# Bands are (10^7,10^12], (10^12,10^30], (10^30,10^60], (10^60,infinity).
# Columns: directions, |y|^3<q, W>1, squares after W>1, all squares,
# all primitive squares. W=q^8/(2^12 |y|^24 k^7).
rows = [[0]*6 for _ in range(4)]
leaders = [None]*4
leader_exp = [None]*4
multipliers = all_cf = max_prec = 0
best_square = None
winners = []

for a in range(2,257):
    for b in range(1, isqrt((a-1)**2 // 2)+1):
        k = a*a-2*b*b
        if k < 2 or isqrt(k)**2 == k:
            continue
        multipliers += 1
        prefix, prec = certified_prefix(a,b,k)
        max_prec = max(max_prec,prec)
        all_cf += len(prefix)
        k7 = k**7
        for n,m in prefix:
            q,A,B = parts(n,m)
            if q <= CUTS[0]:
                continue
            band = (q>CUTS[1]) + (q>CUTS[2]) + (q>CUTS[3])
            row = rows[band]
            row[0] += 1
            y = b*A-a*B
            h = abs(y)
            assert h  # otherwise k is square, by the norm identity
            v, u = h.bit_length()-1, q.bit_length()
            if 3*v < u and h**3 < q:
                row[1] += 1

            # W < 2^upper: skip large powers only if neither a win nor
            # an improvement to this band's exact maximum is possible.
            upper = 8*u-12-24*v-7*(k.bit_length()-1)
            passed = False
            if upper > 0 or leader_exp[band] is None or upper > leader_exp[band]:
                N, D = q**8, (h**24 * k7) << 12
                passed = N > D
                row[2] += passed
                old = leaders[band]
                if old is None or N*old[1] > old[0]*D:
                    leaders[band] = (N,D,a,b,k,n,m,q,y,a*A-2*b*B)
                    leader_exp[band] = floor_log2_ratio(N,D)

            x = a*A-2*b*B
            if x % 64 not in SQ64:
                continue
            p = isqrt(x)
            if p*p != x:
                continue
            row[3] += passed
            row[4] += 1
            d = 2*h*h
            M, P = k*q**4, d*p*k*q
            assert p**4-M == d
            if gcd(p,k*q) != 1:
                continue
            row[5] += 1
            rn, rd = M*M, P**3
            if best_square is None or rn*best_square[1] > rd*best_square[0]:
                best_square = (rn,rd,a,b,k,n,m,q,y,p,M,P)
            if rn > rd:
                assert passed and (2*p*q-1)**4 < k*(2*q*q)**4
                winners.append((a,b,k,n,m,p,q,d,M,P,rn-rd))

print("multipliers, certified CF entries through limit, max predictor precision:",
      multipliers,all_cf,max_prec)
print("rows [directions, loose passes, W>1, W>1 squares, all squares, primitive squares]:")
for band,row in enumerate(rows):
    print(band,row)
    if leaders[band] is not None:
        N,D,a,b,k,n,m,q,y,x = leaders[band]
        assert x*x-2*y*y == k*q**4
        p = isqrt(x)
        print("  exact W maximizer (a,b,k,n,m,q,y,x,floor_log2_W,isqrt_x,x-isqrt_x^2):",
              (a,b,k,n,m,q,y,x,leader_exp[band],p,x-p*p))
print("total columns:", [sum(col) for col in zip(*rows)])
if best_square:
    N,D,*params = best_square
    g = gcd(N,D)
    print("best primitive square: R numerator, denominator; a,b,k,n,m,q,y,p,M,P:",
          N//g,D//g,params)
else:
    print("no primitive squares")
print("winners (a,b,k,n,m,p,q,d,M,P,M^2-P^3):",winners)
```

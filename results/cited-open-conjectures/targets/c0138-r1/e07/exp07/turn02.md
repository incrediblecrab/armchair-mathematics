```python
from math import gcd, isqrt
from fractions import Fraction

# Close the q <= 10^7 gap in the same multiplier box. Certify the
# small-denominator CF prefixes independently, using only integers.
Q = 10**7
B = isqrt(2*Q)

def parts(n, m):
    q = m*m - 2*n*n
    h = 4*m*n
    return q, q*q + h*h, h*(m*m + 2*n*n)

def sign_num(a, b, n, m):
    _, A, C = parts(n, m)
    return b*A - a*C

def small_prefix(a, b):
    # F is strictly decreasing; these signs put tau in (0,1/2).
    # All its convergents are then in [0,1/2], so q >= m^2/2.
    assert sign_num(a,b,0,1) > 0 > sign_num(a,b,1,2)
    lo, hi, den = 0, 1, 2
    while True:
        for _ in range(48):
            mid = lo + hi
            den *= 2
            f = sign_num(a,b,mid,den)
            assert f != 0
            if f > 0:
                lo, hi = mid, 2*hi
            else:
                lo, hi = 2*lo, mid
        l, v, u, w = lo, den, hi, den
        i, n, j, m = 0, 1, 1, 0
        prefix = []
        while v and w:
            digit, r = divmod(l,v)
            other, s = divmod(u,w)
            if digit != other:
                break
            i, n, j, m = n, i+digit*n, m, j+digit*m
            if m > B:
                return prefix
            prefix.append((n,m))
            l, v, u, w = v, r, w, s

def update(records, idx, N, D, obj):
    old = records[idx]
    if old is None or N*old[1] > old[0]*D:
        records[idx] = N,D,obj

# Bands: q=1; 2..100000; 100001..10^7.
rows = [[0]*8 for _ in range(3)]
bestW, bestR = [None]*3, [None]*3
multipliers = 0
wins = []
for a in range(2,257):
    for b in range(1,isqrt((a-1)**2//2)+1):
        k = a*a-2*b*b
        if k < 2 or isqrt(k)**2 == k:
            continue
        multipliers += 1
        for n,m in small_prefix(a,b):
            q,A,C = parts(n,m)
            if q > Q:
                continue
            assert 0 <= 2*n <= m and q > 0
            idx = (q>1) + (q>100000)
            row = rows[idx]
            row[0] += 1
            x,y = a*A-2*b*C,b*A-a*C
            assert y != 0 and x > 0 and x*x-2*y*y == k*q**4
            row[1] += abs(y)**3 < q
            N,D = q**8, 4096*y**24*k**7
            passed = N>D
            row[2] += passed
            obj = (a,b,k,n,m,q,y,x)
            update(bestW,idx,N,D,obj)
            p = isqrt(x)
            if p*p != x:
                continue
            row[3] += passed
            row[4] += 1
            if p*q <= 1 or gcd(p,k*q) != 1:
                continue
            row[5] += 1
            d = 2*y*y
            M,P = k*q**4,d*p*k*q
            assert p**4-M == d
            # p/q is above the quartic root. Its CF cylinder on the
            # lower side ends at the mediant with its lower Farey parent.
            j = pow(p,-1,q) if q>1 else 1
            i = (p*j-1)//q
            assert p*j-i*q == 1
            converges = (p+i)**4 < k*(q+j)**4
            rn,rd = M*M,P**3
            if rn>rd:
                assert passed and converges
                wins.append((obj,p,d,M,P,rn-rd))
            if converges:
                row[6] += 1
                row[7] += rn>rd
                update(bestR,idx,rn,rd,(*obj,p,d,M,P))

print("multipliers, small-q m limit:",multipliers,B)
print("columns: directions, |y|^3<q, W>1, square after W>1, square, primitive, surd convergent, win")
for idx,row in enumerate(rows):
    print(idx,row)
    for label,record in (("W",bestW[idx]),("actual R",bestR[idx])):
        if record:
            N,D,obj = record
            print("  max",label,Fraction(N,D),"at",obj)
small_count = sum(r[0] for r in rows)
print("small-q entries; joint count with first run:",small_count,small_count+2490750)
assert multipliers == 22699 and small_count+2490750 == 2642252
print("winners:",wins)
```

```python
from fractions import Fraction as F
from math import isqrt

def ceildiv(x, y):
    return -((-x) // y)

# log(r) = (2/sqrt(5)) * sum_{t>=0} 1/((2t+1)*5^t).
T = 80
v = sum((F(1, (2*t+1)*5**t) for t in range(T)), F(0))
v_hi = v + F(5, 4*(2*T+1)*5**T)
unit = 1 << 180
s2, s5 = (F(isqrt(i*unit**2), unit) for i in (2, 5))
eps = F(1, unit)
c_lo = (3+2*s2)*s5/(2*v_hi)
c_hi = (3+2*(s2+eps))*(s5+eps)/(2*v)

def normalized_mass(n, h, S):
    # Enclose S*P[n,h]/(binom(n,n-h)^2*(n-h)!).
    u = n-h
    assert 0 < u < h
    tl = th = al = ah = S
    for i in range(u):
        num = (2*h+2*i)*(2*h+2*i+1)*(u-i)
        den = (i+1)*(2*h+i)*(h+i+1)**2
        tl, th = tl*num//den, ceildiv(th*num, den)
        if th <= 2:
            # From term 1 onward the absolute terms decrease:
            # term[m+1]/term[m] < 2u/(h*(m+1)) < 1 for m>=1.
            return (al-th, ah) if i % 2 == 0 else (al, ah+th)
        if i % 2 == 0:
            al, ah = al-th, ah-tl
        else:
            al, ah = al+tl, ah+th
    return al, ah

def test(j, n):
    t = isqrt(2*n*n)
    k = 2*n-t-int((2*t+1)**2 < 8*n*n)
    rad = j+2
    p = j*(j+1)//2 + 8*j + 128
    S = 1 << p
    rb = (3*S+isqrt(5*S*S))//2
    # Remove a common factor and a geometric progression from the row.
    # This preserves L signs at every depth and preserves all local ratios.
    g = F(n-k, (k+1)**2)
    w = {k: F(1)}
    for h in range(k, k+rad):
        w[h+1] = w[h]*F(n-h, (h+1)**2)/g
    for h in range(k-1, k-rad-1, -1):
        w[h] = w[h+1]*g/F(n-h, (h+1)**2)
    a = []
    for h in range(k-rad, k+rad+1):
        l, u = normalized_mass(n, h, S)
        b, d = w[h].as_integer_ratio()
        a.append((l*b//d, ceildiv(u*b, d)))

    first = None
    for depth in range(j+3):
        m = len(a)//2
        for i, (l, u) in enumerate(a):
            if l <= 0:
                raise ArithmeticError(("negative" if u < 0 else "unresolved",
                                       j, n, k+i-m, depth, l, u))
        if m == 0:
            break
        l = S*a[m][0]**2//(a[m-1][1]*a[m+1][1])
        u = ceildiv(S*a[m][1]**2, a[m-1][0]*a[m+1][0])
        assert u <= rb or l >= rb+1, ("unresolved r comparison", j, n, depth)
        if first is None and l >= rb+1:
            first = depth
        if depth in (j, j+1):
            q = 10**12*l//S
            assert q == 10**12*u//S
            if depth == j:
                at_j = q
                margin = 10**6*n*(l-rb-1)//S
                assert margin == 10**6*n*(u-rb)//S
            else:
                at_next = q

        b = [(y[0]**2-x[1]*z[1], y[1]**2-x[0]*z[0])
             for x, y, z in zip(a, a[1:], a[2:])]
        shift = b[len(b)//2][1].bit_length()-p-1
        if shift >= 0:
            a = [(l >> shift, -((-u) >> shift)) for l, u in b]
        else:
            a = [(l << -shift, u << -shift) for l, u in b]
    return k, first, at_j, at_next, margin

old = {6: [2635331801448, 2628581549390, 2622230009299, 2615572736156],
       7: [2625225679388, 2621914382500, 2618621955186, 2615424015832],
       8: [2621866149165, 2620225306960, 2618589119091, 2616976530122]}

print("j base | first center depths for e=-1,0,1,2 | floor(10^6*n*(R_j-r)) for those e | min floor(10^12*R_(j+1))", flush=True)
for j in [*range(6, 41), 48, 56, 64]:
    base = int((1 << j)*c_lo)
    assert base == int((1 << j)*c_hi)
    rows = [test(j, base+e) for e in (-1, 0, 1, 2)]
    if j in old:
        assert [x[2] for x in rows] == old[j]
    print(j, base, [x[1] for x in rows], [x[4] for x in rows],
          min(x[3] for x in rows), flush=True)
```

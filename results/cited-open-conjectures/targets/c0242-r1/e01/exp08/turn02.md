```python
from itertools import combinations, pairwise
from math import ceil

# Certify a cutoff beyond which the SAME two-coordinate collision is
# impossible, so that a finite modular sweep can settle whole half-periods.
M = 192
B = 4*M + 64
S = 1 << B

def atan_inv(d):
    u, k, v = d, 0, 0
    while (a := S // ((2*k+1)*u)):
        v += a if k % 2 == 0 else -a
        u *= d*d
        k += 1
    return v, k+1  # floor errors plus alternating remainder, in scaled units

a, ea = atan_inv(5)
b, eb = atan_inv(239)
pi0, pierr = 16*a-4*b, 16*ea+4*eb
assert 314*S < 100*(pi0-pierr) and pi0+pierr < 4*S

def cosine(m, r):
    # Return an integer approximation to S * 2*cos(pi*r/m), and an
    # absolute error bound in those same integer units.
    if 2*r > m:
        u, e = cosine(m, m-r)
        return -u, e
    x = (pi0*r)//m
    assert 0 <= x < 2*S
    w, total, k = S, S, 0
    while w:
        k += 1
        w = (w*x*x) // (S*S*(2*k-1)*(2*k))
        total += -w if k % 2 else w
    # For exact cosine terms at x/S, each recursively floored term
    # has error <2: after the first step its error contracts by <=1/3.
    # The first omitted term bounds the remaining alternating tail.
    return 2*total, 2*(pierr+1+2*(k+1))

def cutoff(m):
    approx = [cosine(m, r) for r in range(m+1)]
    c = [u for u,e in approx]
    err = 6*max(e for u,e in approx)
    # Any nonzero difference of triple sums of 2*cos is an algebraic
    # integer of degree <=m with conjugates of absolute value <=12.
    assert 2*err * 12**(m-1) < S
    ts, gaps = [], []
    for j in (1, 2, 3):
        v = []
        for r in range(m):
            i = (j*r) % (2*m)
            v.append(c[min(i, 2*m-i)])
        vals = [x+y+z for start in (1,2)
                for x,y,z in combinations(v[start:m:2], 3)]
        vals.sort()
        # A gap <=err must represent exact equality by the norm bound.
        # Between any two unequal triple values there is an adjacent
        # unequal pair; sorting errors cannot invert unequal values.
        low = min(y-x for x,y in pairwise(vals) if y-x > err) - err
        assert low > 0
        g = max(0, B+1-low.bit_length())
        assert (low << g) >= S
        gaps.append(g)

        # A_j = even minus odd triple sum of 2*cos(pi*j*a/m).
        # Some j<=3 is nonzero: otherwise the three power sums of the
        # three nodes 2*cos(pi*a/m) agree, forcing identical triples.
        # Let j be first nonzero, lambda_i=4*cos(pi*i/(2m))**2.
        # If both B sums collide, subtract lambda_(j+1) times the
        # h-1 equation from the h equation. This yields
        # |A_j| <= 12*m^3 * (lambda_(j+2)/lambda_j)**(h-1):
        # lambda_j-lambda_(j+1) >= 4*(2*j+1)/m^2 by sine concavity.
        # Integrating tan(x)>=x and using pi^2/log(2)>14 bounds the
        # eigenvalue ratio by 2**(-14*(j+1)/m^2), strictly.
        bits = g + (12*m**3-1).bit_length()
        den = 14*(j+1)
        s = (m*m*bits + den-1)//den
        ts.append((s-1+14)//15)  # 15*t+1 = h-1
    return max(ts), tuple(gaps)

data = []
for m in range(10, M+1):
    t, gaps = cutoff(m)
    data.append((m,t,gaps))
    if m in (40,60,80,96,112,128,144,160,176,192):
        worst = max(data, key=lambda x:x[1])
        print("m=10..", m, "uniform no-collision t >=", worst[1],
              "worst (m,t,gaps)", worst,
              "half-periods settled by turn 1 + cutoff",
              sum(mm<=80 and tt<=2049 for mm,tt,_ in data), flush=True)
```

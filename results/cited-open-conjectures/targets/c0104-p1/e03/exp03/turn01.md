```python
from fractions import Fraction
from math import prod

def exact_div(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

def det_int(A):
    r, sign, prev = len(A), 1, 1
    for m in range(r - 1):
        t = next((t for t in range(m, r) if A[t][m]), None)
        if t is None:
            return 0
        if t != m:
            A[m], A[t] = A[t], A[m]
            sign = -sign
        p = A[m][m]
        for u in range(m + 1, r):
            c = A[u][m]
            for v in range(m + 1, r):
                A[u][v] = exact_div(p*A[u][v] - c*A[m][v], prev)
        prev = p
    return sign*A[-1][-1]

def det_gauss(A):
    r, sign, prev = len(A), 1, (1, 0)
    for m in range(r - 1):
        t = next((t for t in range(m, r) if A[t][m] != (0, 0)), None)
        if t is None:
            return (0, 0)
        if t != m:
            A[m], A[t] = A[t], A[m]
            sign = -sign
        a, b = A[m][m]
        e, f = prev
        norm = e*e + f*f
        for u in range(m + 1, r):
            c, d = A[u][m]
            for v in range(m + 1, r):
                g, h = A[u][v]
                j, l = A[m][v]
                re = a*g - b*h - c*j + d*l
                im = a*h + b*g - c*l - d*j
                A[u][v] = (exact_div(re*e + im*f, norm),
                           exact_div(im*e - re*f, norm))
        prev = (a, b)
    a, b = A[-1][-1]
    return (sign*a, sign*b)

def evaluations(r, s, x):
    N = s + 3*(r-1)
    def matrix(values):
        return [[values[s+u+2*v] for v in range(r)] for u in range(r)]
    plus, minus, imag = {}, {}, {}
    for n in range(s, N+1):
        plus[n] = x*(x+n)**(n-1)
        minus[n] = x*prod(x+2*h-n for h in range(1, n))
        a, b = x, 0
        for h in range(1, n):
            c, d = x+h, n-h
            a, b = a*c-b*d, a*d+b*c
        imag[n] = (a, b)
    return (det_int(matrix(plus)), det_int(matrix(minus)), *det_gauss(matrix(imag)))

def interpolate(values):
    diffs, newton, fact = list(values), [], 1
    for m in range(len(values)):
        newton.append(exact_div(diffs[0], fact))
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
        fact *= m+1
    p = []
    for m in reversed(range(len(newton))):
        p = [0] + p
        for j in range(len(p)-1):
            p[j] -= m*p[j+1]
        p[0] += newton[m]
    return p

def horner(p, x):
    v = 0
    for c in reversed(p):
        v = x*v+c
    return v

for r in (8, 10):
    for s in (9, 17):
        Jsum = r*(s+r-1)
        S = Jsum + r*(r-1)//2
        data = [evaluations(r, s, x) for x in range(S+2)]
        polys = [interpolate(col) for col in zip(*data[:-1])]
        x = S+1
        assert tuple(horner(p, x) for p in polys) == data[-1]

        residual = [[prod(x*x-(s+u+2*l)**2 for l in range(v))
                     for v in range(r)] for u in range(r)]
        factors = prod(x*prod(x+2*h-n for h in range(1, n))
                       for n in range(s, s+r))
        assert factors*det_int(residual) == data[-1][1]

        lo, hi = (2*r+Jsum+2)//3, (r+2*Jsum)//3
        sums, deviations = [], []
        for k in range(lo, hi+1):
            total, alt, re, im = (p[k] for p in polys)
            # F_k(-i) is the conjugate of F_k(i).
            row = [exact_div(total + (-1)**h*alt + 2*c, 4)
                   for h, c in enumerate((re, im, -re, -im))]
            assert sum(row) == total
            assert all(row[h] == row[(S-k-h) % 4] for h in range(4))
            for h, v in enumerate(row):
                sums.append((v, k, h))
                if total > 0:
                    deviations.append((Fraction(abs(4*v-total), total), k, h))
        neg = [t for t in sums if t[0] < 0]
        print("r,s,S,k-range:", r, s, S, (lo, hi),
              "positive/zero/negative:", sum(v>0 for v,_,_ in sums),
              sum(v==0 for v,_,_ in sums), len(neg))
        if neg:
            print("most negative (sum,k,h):", min(neg))
        elif (r, s) == (8, 9):
            print("smallest (sum,k,h):", min(sums))
        if deviations:
            peak, k, h = max(deviations)
            if 0 < peak <= 1:
                e = (peak.denominator//peak.numerator).bit_length()-1
                print("max |4*sum/F_k(1)-1| in (2^(-%d),2^(-%d)], at k,h:"
                      % (e+1, e), k, h)
            else:
                print("max relative deviation:", peak, "at", k, h)
```

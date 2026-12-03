```python
from math import comb

def row(j):
    a = [1]
    for i in range(j):
        a.append(a[-1] * (j-i) // (i+1))
    return a

def mass(a, s):
    j = len(a)-1
    return a[(j+s)//2] if abs(s) <= j and (j+s) % 2 == 0 else 0

def maximizers(n, r):
    # n even, r odd. An edge crosses a threshold exactly when its
    # midpoint (the sum excluding the flipped sign) equals r or -r.
    best = -1
    opts = []
    a = [1]
    for m in range(1, n+1):
        for v in range((n-m) % 2, n-m+1, 2):
            cuts = mass(a, r-v) + mass(a, -r-v)
            # Common denominator 4^(n-1) for (I/sqrt(m))^2.
            score = (m * cuts * cuts) << (2*(n-m))
            if score > best:
                best, opts = score, [(m,v)]
            elif score == best:
                opts.append((m,v))
        a = [x+y for x,y in zip([0]+a, a+[0])]
    return best, opts

def error_certificate(m, v, r, k):
    # For each complement assignment, count vertices in monochromatic
    # antipodal pairs of each color. Every affine threshold must make
    # at least half the smaller count in errors.
    inner = [(abs(2*i-k), w) for i,w in enumerate(row(k))]
    charge = 0
    for j,w in enumerate(row(m-k)):
        u = abs(v+2*j-(m-k))
        neg = sum(z for s,z in inner if u+s < r)
        pos = sum(z for s,z in inner if abs(u-s) >= r)
        charge += w * min(neg, pos)
    return charge, 1 << (m+1)

print("n  maximizing (m,|v|)  floor(10^6 I²/m)  floor(10^6 error lower bound)")
for h in (3,5,7,9,11,15,21):
    n, r = 4*h*h, h
    best, opts = maximizers(n,r)
    certs = [error_certificate(m,v,r,(m+3)//4) for m,v in opts]
    print(n, opts, (10**6*best) >> (2*(n-1)),
          min(10**6*num//den for num,den in certs))
```

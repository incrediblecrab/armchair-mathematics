```python
from math import isqrt, pi, sqrt

def experiment(n):
    m = 5*n
    w = 5*m
    T = (5*m*m - 5*m + 4)//2

    # After step j, g holds the needed lower half of [w+j choose j]_q.
    g = [1] * (min(T, w//2) + 1)
    for j in range(2, m+1):
        old_degree = w*(j-1)
        cap = min(T, w*j//2)
        g.extend([g[old_degree-s] for s in range(len(g), cap+1)])
        for s in range(cap, w+j-1, -1):
            g[s] -= g[s-w-j]
        for s in range(j, cap+1):
            g[s] += g[s-j]

    def delta(s):
        return 0 if s < 0 else g[s] - (g[s-1] if s else 0)

    def masses(t):
        endpoint = pos = neg = 0
        u = 0
        while m*u - u//2 <= t:
            lo = t - m*u + (u+2)//3
            hi = t - m*u + u//2
            endpoint += delta(hi) - delta(lo-1)
            for s in range(max(0, lo), hi+1):
                d = delta(s) - delta(s-1)
                if d < 0:
                    neg -= d
                else:
                    pos += d
            u += 1
        assert endpoint == pos-neg
        return endpoint, pos, neg

    # For x=h/4 choose floor(5m^2/2 - x*sigma), using only integers.
    points = [("mid", T)]
    for h in (1, 2, 3, 4, 5, 6, 8):
        num = h*h*5*m*m*(6*m+1)
        ceil_twice_offset = 1 + isqrt((num-1)//48)
        t = (5*m*m-ceil_twice_offset)//2
        if 2 <= t < T:
            points.append((f"{h}/4", t))

    print(f"n={n} m={m}; x_target t sign(raw_curvature) neg>0 "
          "floor(1e6*neg/pos) floor(1e6*coefficient/midpoint)", flush=True)
    for label, t in points:
        c, p, b = masses(t)
        if label == "mid":
            mid = c
            scaled = (c * 30*m**4 * 5**(5*m)) / 6**(6*m)
            print("midpoint / leading prediction (approx):", scaled*pi/sqrt(3))
            if n in (4, 61):
                print("exact midpoint coefficient:", c)
                print("exact midpoint negative mass (absolute):", b)
        raw = delta(t)-delta(t-1)
        print(label, t, (raw > 0)-(raw < 0), b > 0,
              10**6*b//p if p else None, 10**6*c//mid if mid else None)
        if c < 0:
            print("COUNTEREXAMPLE n,k,positive_mass,negative_mass,coefficient:",
                  n, t, p, b, c, flush=True)
    print(flush=True)

for n in (4, 16, 32, 61, 64, 80):
    experiment(n)
```

```python
from math import comb, factorial, prod

def deletion_values(r, s, t):
    n = r + 1
    c = [prod(h + (m + 1 - h)*t for h in range(1, m + 1))
         for m in range(s + 2*r + 1)]
    H = [[c[s+i+j] for j in range(n)] + [int(i == j) for j in range(n)]
         for i in range(n)]
    prev = 1
    for k in range(n):
        row = H[k]
        pivot = row[k]
        assert pivot != 0
        for i in range(n):
            if i != k:
                z = H[i][k]
                H[i] = [(pivot*a - z*b)//prev for a, b in zip(H[i], row)]
        prev = pivot
    return {(u, v): (-1)**(u+v)*H[v][n+u]
            for u in range(n) for v in range(u, n)}

def interpolate(values, D):
    diff = values[:D+1]
    newton = []
    for k in range(D+1):
        q, rem = divmod(diff[0], factorial(k))
        assert rem == 0
        newton.append(q)
        diff = [b-a for a, b in zip(diff, diff[1:])]
    p = [newton[D]]
    for k in reversed(range(D)):
        p = ([newton[k] - k*p[0]]
             + [a-k*b for a, b in zip(p, p[1:])] + [p[-1]])
    return p

def evaluate(p, t):
    z = 0
    for a in reversed(p):
        z = z*t + a
    return z

for r in (6, 8, 10):
    for s in (0, 4):
        L = r*(s+r+1)
        samples = [deletion_values(r, s, t) for t in range(L+2)]
        norms = [factorial(k)*factorial(s+k) for k in range(r+1)]
        full = prod(norms)
        pos = zero = neg = rising = 0
        smallest = first_negative = None
        for u, v in samples[0]:
            D = L-u-v
            values = [sample[u, v] for sample in samples]
            p = interpolate(values, D)
            assert all(evaluate(p, t) == values[t] for t in range(L+2))
            assert p == p[::-1]
            # Independent factorial-moment check via monic Laguerre coefficients.
            def lag(k, i):
                return comb(k, i)*(factorial(s+k)//factorial(s+i))
            assert p[0] == sum((full//norms[k])*lag(k, u)*lag(k, v)
                               for k in range(v, r+1))
            rising += all(p[j] > p[j-1] for j in range(1, D//2+1))
            for j, a in enumerate(p):
                pos += a > 0
                zero += a == 0
                neg += a < 0
                item = (a, u, v, j)
                if smallest is None or item < smallest:
                    smallest = item
                if a < 0 and first_negative is None:
                    I = tuple(i for i in range(r+1) if i != u)
                    J = tuple(s+1+i for i in range(r+1) if i != v)
                    first_negative = dict(I=I, J=J, x=r, a=D-j, b=j, coefficient=a)
            if (r, s, u, v) == (6, 0, 6, 6):
                print("Example: r=6 s=0 u=v=6, D =", D, "coefficients j=0,1,2:", p[:3])
        print(dict(r=r, s=s, minors=len(samples[0]), positive=pos, zero=zero,
                   negative=neg, strictly_rising_to_middle=rising,
                   minimum_and_uvj=smallest, first_negative=first_negative), flush=True)
```

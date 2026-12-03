```python
from itertools import combinations, product
from math import factorial, prod

def quo(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

def evaluate(r, q, tails, t):
    b = r - q
    js = sorted({j for tail in tails for j in tail})
    f = [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
         for n in range(js[-1] + r)]

    # Eliminate [A | U^T] once at this t, then solve A X = det(A) U^T.
    M = [[f[i+j] for j in range(r)] for i in range(q)]
    prev = 1
    for k in range(q - 1):
        p = M[k][k]
        assert p != 0
        for i in range(k + 1, q):
            u = M[i][k]
            for j in range(k + 1, r):
                M[i][j] = quo(p*M[i][j] - u*M[k][j], prev)
        prev = p
    delta = M[-1][q-1]
    assert delta != 0
    X = [[0]*b for _ in range(q)]
    for i in reversed(range(q)):
        for s in range(b):
            X[i][s] = quo(delta*M[i][q+s] -
                          sum(M[i][k]*X[k][s] for k in range(i+1, q)), M[i][i])

    cols = {j: tuple(delta*f[q+s+j] - sum(X[h][s]*f[h+j] for h in range(q))
                     for s in range(b)) for j in js}
    divisor = delta**(b-1)
    for tail in tails:
        if b == 2:
            (a,d), (c,e) = (cols[j] for j in tail)
            v = a*e - c*d
        else:
            (a,d,g), (c,e,h), (u,vv,w) = (cols[j] for j in tail)
            v = a*(e*w-vv*h) - c*(d*w-vv*g) + u*(d*h-e*g)
        yield tail, quo(v, divisor)

def interpolate(values):
    layer = values
    newton = []
    fac = 1
    for k in range(len(values)):
        newton.append(quo(layer[0], fac))
        fac *= k+1
        layer = [v-u for u, v in zip(layer, layer[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        p = ([newton[k]-k*p[0]] +
             [p[j-1]-k*p[j] for j in range(1, len(p))] + [p[-1]])
    return p

def scan(r, q, tails):
    degrees = {z: sum(range(r))+sum(range(q))+sum(z) for z in tails}
    values = {z: [] for z in tails}
    for t in range(max(degrees.values()) + 2):
        active = [z for z in tails if t <= degrees[z]+1]
        for z, h in evaluate(r, q, active, t):
            values[z].append(h)

    total = neg = zero = increasing = edge_only = 0
    for z, samples in values.items():
        D = degrees[z]
        p = interpolate(samples[:-1])
        extra = 0
        for c in reversed(p):
            extra = extra*(D+1) + c
        J = (*range(q), *z)
        edge = prod(factorial(j) for j in J)*prod(v-u for u,v in combinations(J, 2))
        assert extra == samples[-1] and p[0] == edge and p == p[::-1]
        lo = min(p)
        total += len(p)
        neg += sum(c < 0 for c in p)
        zero += p.count(0)
        increasing += all(p[k-1] < p[k] for k in range(1, D//2+1))
        edge_only += lo == edge and p.count(lo) == 2
        if lo < 0 or z in ((41,42), (29,46,63)):
            print("rank", r, "tail", z, "D", D, "minimum", lo,
                  "indices", [k for k,c in enumerate(p) if c == lo], flush=True)
    print("rank", r, "minors", len(tails), "degree range",
          (min(degrees.values()), max(degrees.values())), "coefficients", total,
          "negative", neg, "zero", zero, "strictly increasing to middle", increasing,
          "minimum only at endpoints", edge_only, flush=True)

scan(11, 9, [(L,L+1) for L in range(9,74)])
scan(16, 13, [(12+x,12+x+y,12+x+y+z)
              for x,y,z in product((1,9,17,33), repeat=3)])
```

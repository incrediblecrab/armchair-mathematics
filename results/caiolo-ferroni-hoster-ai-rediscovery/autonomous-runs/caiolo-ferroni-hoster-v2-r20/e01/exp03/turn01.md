```python
from math import comb, gcd
from functools import reduce
from sympy import primerange, Poly, symbols

def pencil(R, q, k, keep):
    Q = [[1]]
    for n in range(1, R + 1):
        Q.append([1] + [Q[n-1][i-1] + q**i * Q[n-1][i]
                         for i in range(1, n)] + [1])
    F, G = {(0, 0): [1]}, {}
    for d in range(1, R + 1):
        for j in range(0 if keep else 1, min(2, d) + 1):
            f, h = [0]*(d+1), [0]*(d+1)
            for (e, l), v in F.items():
                if e >= d or l > j or e-l > d-j:
                    continue
                gap = d-e
                n = (k if (j, l) == (2, 1) else Q[j][l])
                n *= Q[d-j][e-l] * q**(l*(d-j-e+l)) * (-1)**gap
                for i, t in enumerate(v):
                    w = n*t
                    # Prop. 4.6: subtract w*(1+x+...+x^gap).
                    for s in range(i, i+gap+1):
                        f[s] -= w
                    # Prop. 4.7: H = F + sum (-x)^gap N F_lower.
                    h[i+gap] += w
            F[d, j] = f
            if j == 2:
                p = [a+b for a, b in zip(f, h)]
                assert p[-1] == 0 and p[:-1] == p[-2::-1]
                g = []
                for i in range((d-1)//2+1):
                    g.append(p[i] - sum(g[t]*comb(d-1-2*t, i-t)
                                        for t in range(i)))
                G[d] = tuple(g)
    return G

def D(g):
    a, b, c = g
    return b*b - 4*a*c

def shift(g, s, u):
    return tuple(a+u*b for a, b in zip(g, s))

def quadratic(g, s):
    C, A = D(g), D(s)
    return C, D(shift(g, s, 1))-C-A, A  # powers of u=k-2

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

for keep in (False, True):
    cols = [[], [], []]
    minima, interior = [], 0
    for q in sorted(set(range(2, 35)) | set(primerange(2, 1000))):
        g = pencil(6, q, 2, keep)[6]
        g3 = pencil(6, q, 3, keep)[6]
        s = tuple(b-a for a, b in zip(g, g3))
        C, B, A = coeff = quadratic(g, s)
        if q <= 34:
            for v, t in zip(cols, coeff):
                v.append(t)
        if q in (2, 3, 5):
            print("r6 keep,q,G(k=2),slope,D(k=2):", keep, q, g, s, C)
        if q in set(primerange(2, 1000)):
            pts = {0, q-1}
            if A > 0:
                u = (-B)//(2*A)
                pts.update(t for t in (u, u+1) if 0 < t < q-1)
            val, u = min((C+B*t+A*t*t, t) for t in pts)
            minima.append((val, q, u+2))
            interior += (0 < u < q-1)
            if val <= 0:
                print("NONPOSITIVE D:", keep, q, u+2, shift(g,s,u), val)
    print("r6 keep,prime fields,smallest (D,q,k),interior minima:",
          keep, len(minima), min(minima), interior)
    # Degree <=30: a rank-six flag count has q-degree <= binom(6,2)
    # (sum of the subspace-count degrees along the flag).
    # D(q,2+u) = sum_{j=0}^2 u^j sum_i delta^i col_j(2)*binom(q-2,i).
    for j, v in enumerate(cols):
        w = differences(v)
        print("Newton column u^%d: constant,degree,negative indices,tail" % j,
              w[0], max((i for i,t in enumerate(w) if t), default=-1),
              [i for i,t in enumerate(w) if t < 0], w[31:])

def primitive(a):
    g = reduce(gcd, a, 0)
    return [v//g for v in a] if g else []

def negrem(a, b):
    a = a[:]
    while len(a) >= len(b):
        t, k = a[-1], len(a)-len(b)
        s, c = (1 if b[-1] > 0 else -1), abs(b[-1])
        a = [c*v for v in a]
        for i, v in enumerate(b):
            a[k+i] -= s*t*v
        while a and not a[-1]:
            a.pop()
        a = primitive(a)
    return [-v for v in a]

def variations(v):
    s = [t > 0 for t in v if t]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    a = primitive(g)
    assert a[0] and a[-1]
    seq = [a, primitive([i*a[i] for i in range(1,len(a))])]
    while seq[-1]:
        seq.append(negrem(seq[-2], seq[-1]))
    seq.pop()
    if len(seq[-1]) > 1:
        z = symbols("z")
        p = Poly.from_list(a[::-1], z).sqf_part()
        return sturm(tuple(map(int,p.all_coeffs()[::-1])))
    vm = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    v0 = variations([p[0] for p in seq])
    return len(a)-1, vm-v0

qs = list(primerange(2, 32))
counts = {r: [0,0] for r in range(7,15)}
for keep in (False, True):
    for q in qs:
        g2, g3 = (pencil(14,q,k,keep) for k in (2,3))
        for r in counts:
            s = tuple(b-a for a,b in zip(g2[r],g3[r]))
            for k in range(2,q+2):
                g = shift(g2[r],s,k-2)
                deg, neg = sturm(g)
                counts[r][0] += 1
                counts[r][1] += neg != deg
                if neg != deg:
                    print("CANDIDATE r,q,k,keep,G,sqf degree,negative roots:",
                          r,q,k,keep,g,deg,neg, flush=True)
                    raise SystemExit
print("Higher ranks; primes:", qs, "rank: [tested, failed]:", counts)
```

```python
from math import comb, factorial
from functools import cache
import sympy as s

x = s.symbols("x")

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def chow(a, b, R, q, N):
    flats = [(i, j) for i in range(min(a, R-1)+1)
             for j in range(min(b, R-1-i)+1)]
    H = {}
    for i, j in sorted(flats, key=sum, reverse=True):
        D = R-i-j
        # Y[u,T] - W[u,T] H[T,T], with H[T,T]=1.
        h = [(-1)**(D+1)] * D
        for (k, l), v in H.items():
            if k < i or l < j:
                continue
            d = k+l-i-j
            z = gaussian(a-i, k-i, q) * (1 if l == b else comb(N-j, l-j))
            c = (-1)**(d+1) * z
            for t, vt in enumerate(v):
                w = c*vt
                for e in range(t, t+d+1):
                    h[e] += w
        H[i, j] = h
    h = H[0, 0]
    assert h == h[::-1]
    return h

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i] - sum(v*comb(d-2*j, i-j) for j,v in enumerate(g)))
    return g

def disc(g):
    if len(g) == 3:
        c,b,a = g
        return b*b-4*a*c
    if len(g) == 4:
        d,c,b,a = g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    e,d,c,b,a = g
    I = c*c-3*b*d+12*a*e
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    v, r = divmod(4*I**3-J*J, 27)
    assert r == 0
    return v

def shifted_coeffs(values):
    # Return coefficients in z of D! f(base+z) from D+1 consecutive values.
    D = len(values)-1
    differences = []
    while values:
        differences.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    p = []
    for k in range(D, -1, -1):
        p = [a-k*b for a,b in zip([0]+p, p+[0])]
        p[0] += differences[k]*(factorial(D)//factorial(k))
    return p

def sturm(h):
    p = s.Poly.from_list(h[::-1], x, domain=s.QQ).sqf_part()
    chain = p.sturm()
    left = [int(s.sign(f.LC()))*(-1)**f.degree() for f in chain]
    right = [int(s.sign(f.eval(0))) for f in chain]
    def variations(v):
        v = [a for a in v if a]
        return sum(a != b for a,b in zip(v,v[1:]))
    return p.degree(), variations(left)-variations(right), left, right

assert chow(0, 3, 3, 2, 4) == [3,11,3]

for a, line, R in [(6,True,7),(7,True,9),(8,True,10),(6,False,6)]:
    N0 = 3 if line else 1
    m = (R-1)//2
    # In a flat flag, PG extension factors have total q-degree <= binom(a,2).
    # A line flag chooses at most one point. A free flag chooses <= R-1 points.
    Q = (2*m-2)*comb(a,2)
    B = (2*m-2)*(1 if line else R-1)
    def H(q,N):
        return chow(a, 2 if line else N, R, q, N)
    h0 = H(2,N0)
    g0 = gamma(h0)
    print("family", (a, "line" if line else "free", R),
          "base (q,N)", (2,N0), "H ascending", h0,
          "gamma ascending", g0, "gamma Sturm", sturm(g0), flush=True)
    tables = [[],[],[]]
    for q in range(2,Q+3):
        h = H(q,N0)
        if line:
            step = [v-u for u,v in zip(h,H(q,N0+1))]
        rows = [[],[],[]]
        for j in range(B+1):
            N = N0+j
            hj = [u+j*v for u,v in zip(h,step)] if line else H(q,N)
            g = gamma(hj)
            data = [disc(g), g[-1], g[0]]
            for row, v in zip(rows,data):
                row.append(v)
            if data[0] <= 0 and len(s.factorint(q)) == 1:
                degree,count,L,U = sturm(hj)
                if count < degree:
                    print("WITNESS", (a,2 if line else N,R,q,N),
                          "H ascending",hj,"sqf degree/count/signs",degree,count,L,U)
                    raise SystemExit
        for table,row in zip(tables,rows):
            table.append(shifted_coeffs(row))
    for label,table in zip(("discriminant","gamma leading","gamma constant"),tables):
        cols = [shifted_coeffs(list(v)) for v in zip(*table)]
        support = [(i,j,c) for j,col in enumerate(cols)
                   for i,c in enumerate(col) if c]
        neg = [(i,j) for i,j,c in support if c<0]
        print(label, "degrees (q,N)", (max(i for i,j,c in support),
              max(j for i,j,c in support)), "positive/negative coefficients in",
              "(q-2,N-N0)", (len(support)-len(neg),len(neg)),
              "first negative indices",neg[:8],
              "value at base",cols[0][0]//(factorial(Q)*factorial(B)),flush=True)
```

```python
from functools import cache
from math import comb, gcd
from fractions import Fraction
from collections import Counter

# Types: zero intersection, deleted point, matched retained point, whole line.
adim = (0, 0, 1, 2)
bdim = (0, 1, 1, 2)
allowed = ((0, 1, 2, 3), (1, 3), (2, 3), (3,))

@cache
def gaussian(n, k, p):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, p) + p**k * gaussian(n-1, k, p)

@cache
def lifts(n, u, U, target_trace_dim, p):
    return gaussian(n-u, U-u, p) * p**((2-target_trace_dim)*(U-u))

@cache
def layout(a, b):
    # u,v are dimensions of the images modulo W, not dimensions of the flats.
    states = sorted(((u+v+bdim[t], u, v, t)
                     for t in range(4) for u in range(a-1) for v in range(b-1)
                     if t != 1 or v > 0), reverse=True)
    rows = []
    for i, (rank, u, v, t) in enumerate(states):
        row = []
        for j in range(1, i):  # handle the unique top separately
            R, U, V, T = states[j]
            if R > rank and U >= u and V >= v and T in allowed[t]:
                row.append((j, R-rank, U, V, T))
        rows.append(row)
    assert states[0] == (a+b-2, a-2, b-2, 3) and states[-1] == (0, 0, 0, 0)
    return states, rows

def gamma(a, b, q, Q):
    r = a+b-2
    states, rows = layout(a, b)
    H = [[1]]
    for (rank, u, v, t), row in zip(states[1:], rows[1:]):
        c = r-rank
        # B_F,top - K_F,top = (-1)^(c+1) (1+...+x^(c-1)).
        diff = [0]*(c+1)
        diff[0] = (-1)**(c+1)
        for j, d, U, V, T in row:
            directions = (Q-q if T == 1 else q+1) if t == 0 and T in (1,2) else 1
            if not directions:
                continue
            n = (directions * lifts(a-2, u, U, adim[T], q)
                            * lifts(b-2, v, V, bdim[T], Q))
            scale = n if d % 2 else -n
            for k, h in enumerate(H[j]):
                w = scale*h
                diff[k] += w
                diff[k+d+1] -= w
        for k in range(1, c):
            diff[k] += diff[k-1]
        h = diff[:c]
        assert h == h[::-1]
        H.append(h)
    h = H[-1]
    expected_mu = q**(comb(a,2)-1)*Q**comb(b-1,2)*(Q**(b-1)-Q+q)
    assert h[0] == expected_mu, (a,b,q,Q,h[0],expected_mu)
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k]-sum(g[i]*comb(r-1-2*i,k-i) for i in range(k)))
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def sturm(g):
    p = primitive(list(g))
    s = [p, primitive([i*p[i] for i in range(1,len(p))])]
    while s[-1]:
        a, b = s[-2][:], s[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            lc, m = a[-1], abs(b[-1])
            k = lc if b[-1] > 0 else -lc
            a = [m*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= k*v
            a = primitive(a)
        s.append([-v for v in a])
    s.pop()
    def variations(values):
        z = [v > 0 for v in values if v]
        return sum(x != y for x,y in zip(z,z[1:]))
    return (variations([p[-1]*(-1)**(len(p)-1) for p in s]),
            variations([p[0] for p in s]))

orders = [2,3,4,5,7,8,9,11,13,16,19,23,25,27,31,32,49,64,81,121,256,
          1024,65536,2**32,2**64]
for r in (7,9):
    for a in range(3,r):
        b = r+2-a
        counts, worst = Counter(), None
        for qi,q in enumerate(orders):
            for Q in orders[qi:]:
                g = gamma(a,b,q,Q)
                V = sturm(g)
                counts[V] += 1
                if V[0]-V[1] != len(g)-1 or min(g) <= 0:
                    print("INVESTIGATE",a,b,q,Q,g,V,flush=True)
                    raise SystemExit
                for j in range(1,len(g)-1):
                    ratio = Fraction(g[j]**2,g[j-1]*g[j+1])
                    if worst is None or ratio < worst[0]:
                        worst = ratio,q,Q,j
        w,q,Q,j = worst
        print("r,a,b",r,a,b,"Sturm",dict(counts),
              "min ratio in [k/1000,(k+1)/1000), k =",int(1000*w),
              "at",q,Q,j,"sample Gamma(2,3)",gamma(a,b,2,3),flush=True)
```

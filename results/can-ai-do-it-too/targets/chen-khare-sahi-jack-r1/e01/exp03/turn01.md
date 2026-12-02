```python
from fractions import Fraction as Q
from math import lcm

L, D = 128, 10
parts, covers, dims = {}, {}, {}
for d in range(1, D + 1):
    P = [(d-b-c, b, c) for c in range(d//3 + 1)
         for b in range(c, (d-c)//2 + 1)]
    parts[d] = P
    # At equal size in rank three, only the first and last parts matter.
    below = [{k for k, y in enumerate(P)
              if x != y and x[0] >= y[0] and x[2] <= y[2]} for x in P]
    covers[d] = [(i, j) for i in range(len(P)) for j in sorted(below[i])
                 if not any(j in below[k] for k in below[i])]
    dims[d] = [(a-b+1)*(a-c+2)*(b-c+1)//2 for a, b, c in P]

def disc(A, B, C):
    return A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C

def sequences(A, B, C):
    p = [3, A, A*A-2*B]
    for k in range(3, D+1):
        p.append(A*p[-1] - B*p[-2] + C*p[-3])
    h = [0, 0, 1]  # h[k+2] denotes h_k, including k=-2,-1.
    for k in range(1, D+3):
        h.append(A*h[-1] - B*h[-2] + C*h[-3])
    return p, h

def six_M(p, a, b, c):
    return (p[a]*p[b]*p[c] - p[a+b]*p[c] - p[a+c]*p[b]
            - p[b+c]*p[a] + 2*p[a+b+c])

def schur(h, a, b, c):
    x, y, z = h[a+2:a+5]
    r, s, t = h[b+1:b+4]
    f, g, k = h[c:c+3]
    return x*(s*k-t*g) - y*(r*k-t*f) + z*(r*g-s*f)

p1, h1 = sequences(3, 3, 1)
for d, P in parts.items():
    assert all(six_M(p1, *x) == 6 for x in P)
    assert [schur(h1, *x) for x in P] == dims[d]

neg_disc = 0
survive = [0]*(D+1)
negative = [0]*(D+1)
zeros = [0]*(D+1)
negative_points = [0]*(D+1)
minimum = [None]*(D+1)
witness = None

for i in range(L+1):
    for j in range(i+1):
        # Scale the roots by L, so degree-d evaluations acquire a factor L**d.
        A, B, C = 3*L, 3*i*L, j*L**2
        delta = disc(A, B, C)
        if delta >= 0:
            continue
        neg_disc += 1
        p, h = sequences(A, B, C)
        for d in range(1, D+1):
            P, E = parts[d], covers[d]
            M = [six_M(p, *x) for x in P]
            if min(M) < 0 or any(M[k] < M[l] for k, l in E):
                break
            survive[d] += 1
            if d < 6:
                continue
            S = [Q(schur(h, *x), dim*L**d) for x, dim in zip(P, dims[d])]
            hit = False
            for k, l in E:
                gap = S[k] - S[l]
                if minimum[d] is None or gap < minimum[d][0]:
                    minimum[d] = (gap, i, j, P[k], P[l])
                zeros[d] += (gap == 0)
                if gap < 0:
                    negative[d] += 1
                    hit = True
                    u, v = Q(i, L), Q(j, L)
                    key = (d, lcm(u.denominator, v.denominator), i, j, P[k], P[l])
                    if witness is None or key < witness[0]:
                        witness = (key, u, v, Q(delta, L**6), S[k], S[l], gap)
            negative_points[d] += hit

print("grid points:", (L+1)*(L+2)//2, "negative discriminants:", neg_disc)
print("d | partitions | covers | cumulative generator-pass points")
for d in parts:
    print(d, len(parts[d]), len(covers[d]), survive[d])
print("d | Schur tests | zero gaps | negative gaps | points with negative gap | minimum (gap,i,j,upper,lower)")
for d in range(6, D+1):
    print(d, survive[d]*len(covers[d]), zeros[d], negative[d], negative_points[d], minimum[d])

if witness is not None:
    key, u, v, delta, upper_value, lower_value, gap = witness
    d, _, i, j, upper, lower = key
    print("CERTIFICATE:", "u,v =", u, v, "discriminant =", delta,
          "upper,lower =", upper, lower, "Schur values =", upper_value, lower_value,
          "difference =", gap)
    p, _ = sequences(3*L, 3*i*L, j*L**2)
    print("degree | minimum normalized monomial | minimum normalized cover gap")
    for r in range(1, d+1):
        M = [Q(six_M(p, *x), 6*L**r) for x in parts[r]]
        print(r, min(M), min((M[k]-M[l] for k, l in covers[r]), default=None))
```

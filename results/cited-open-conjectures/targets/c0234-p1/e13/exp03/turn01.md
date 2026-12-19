```python
from math import prod
from sympy.polys.domains import GF
from sympy.polys.rings import ring

q, n = 137, 23

# Pairs represent a + b*s, with s^2 = 3.
def mul(z, w):
    a, b = z
    c, d = w
    return ((a*c + 3*b*d) % q, (a*d + b*c) % q)

def power(z, m):
    r = (1, 0)
    while m:
        if m & 1:
            r = mul(r, z)
        z = mul(z, z)
        m //= 2
    return r

z = power((2, 1), 6)
order = next(i for i in range(1, q + 2) if power(z, i) == (1, 0))
print("zeta, order, Frobenius=inverse:", z, order, power(z, q) == power(z, order-1))

seq = [2, 99]
for i in range(n-1):
    seq.append((99*seq[-1] - seq[-2]) % q)
w = seq[:n]
root_traces = [tuple((a+b) % q for a, b in zip(power(z, i), power(z, (-i) % n)))
               for i in range(n)]
print("half-word:", w)
print("next letter, product, zero letters, matches root traces:",
      seq[n], prod(w) % q, w.count(0), root_traces == [(a, 0) for a in w])

R, X = ring("X", GF(q))
O, E = R.zero, R.one
I = (E, O, O, E)

def matmul(M, N):
    a,b,c,d = M
    e,f,g,h = N
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

P = I
for t in w:
    P = matmul(P, (t*X, E, E, O))
F = I
for j,t in enumerate(w+w):
    F = matmul(F, (E,t*X,O,E) if j % 2 == 0 else (E,O,t*X,E))
trace = P[0]+P[3]
print("trace (degree, coefficient):", [(d[0], int(c)) for d,c in trace.terms()])
print("det(P)=-1, shears=P^2, P^2=I+2X^23 P:",
      P[0]*P[3]-P[1]*P[2] == -E, F == matmul(P,P),
      matmul(P,P) == tuple(e+2*X**n*a for e,a in zip(I,P)))

def replay(k):
    l, r = [0]*(k+1), [0]*(k+1)
    walk = [tuple(l), tuple(r)]
    for j,t in enumerate(w+w):
        moving, fixed = (l,r) if j % 2 == 0 else (r,l)
        moving[0] = (moving[0]+t) % q
        for i in range(2,k+1):
            rhs = r[0]*l[i-2] if i % 4 in (2,3) else l[0]*r[i-2]
            moving[i] = (rhs-fixed[i]) % q
            if j % 2 == 0 and i == 2:
                l[1] = l[2]
        walk.append(tuple(moving))
    cycle = walk[:-2]
    bad_edges = backtracks = 0
    for j,a in enumerate(cycle):
        b = cycle[(j+1) % len(cycle)]
        L,H = (a,b) if j % 2 == 0 else (b,a)
        bad_edges += (L[1] != L[2] or H[1] != 0 or any(
            (L[i]+H[i]-(H[0]*L[i-2] if i % 4 in (2,3) else L[0]*H[i-2])) % q
            for i in range(2,k+1)))
        backtracks += a == cycle[(j+2) % len(cycle)]
    return dict(k=k, length=len(cycle), final_edge_is_zero=walk[-2:] == walk[:2],
                bad_cyclic_edges=bad_edges, cyclic_backtracks=backtracks,
                distinct_left=len(set(cycle[::2])), distinct_right=len(set(cycle[1::2])))

for k in (41,42):
    print(replay(k))
```

```python
from collections import Counter, deque
from fractions import Fraction as F
import sympy as sp

def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2 * step):
            for j in range(start, start + step):
                x, y = a[j], a[j + step]
                a[j], a[j + step] = x + y, x - y
        step *= 2
    return a

for h in range(1, 6):
    q = 2**h
    k = q*q
    n = 4*k
    # z = x + q*y; the bits of values k and 2*k are the last two coordinates.
    S = [z + k*(((z % q) & (z // q)).bit_count() % 2) + 2*k for z in range(k)]
    dist = [-1]*n
    dist[0] = 0
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for s in S:
            w = v ^ s
            if dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)

    assert Counter(dist) == {0: 1, 1: k, 2: 2*(k-1), 3: k, 4: 1}
    assert dist[k] == 4
    back = [sum(dist[v ^ s] == r-1 for s in S) for v, r in enumerate(dist)]
    c = [0, 1, k//2, k-1, k]
    assert all(back[v] == c[r] and r % 2 == v // (2*k)
               for v, r in enumerate(dist))

    steps = set(S)
    spectrum = walsh(int(v in steps) for v in range(n))
    assert sorted(set(spectrum), reverse=True) == [k, q, 0, -q, -k]
    T = [a for a, ev in enumerate(spectrum) if ev == q]
    kernel = walsh(int(ev == q) for ev in spectrum)
    u = tuple(F(kernel[dist.index(r)], len(T)) for r in range(5))
    assert all(kernel[v] == len(T)*u[r] for v, r in enumerate(dist))
    R = tuple(i*i*(1-u[1])/(1-u[i]) for i in (3, 4))

    geodesic = [S[z] for z in (0, 1, q, q+1)]
    assert geodesic[0] ^ geodesic[1] ^ geodesic[2] ^ geodesic[3] == k
    W = Counter(sum((a & s).bit_count() % 2 for s in geodesic) for a in T)
    mu = F(sum(w*m for w, m in W.items()), len(T))
    nu = F(sum(w*(w-1)*m for w, m in W.items()), len(T))
    assert mu == 2-F(2, q) and nu == 3*(mu-1)

    # Product vertices (S[0]+S[1],0) and (S[0],S[0]); extra zero factors
    # contribute no backward neighbors.
    pairs = [(S[0] ^ S[1], 0), (S[0], S[0])]
    assert all(dist[x]+dist[y] == 2 for x, y in pairs)
    product_back = tuple(back[x]+back[y] for x, y in pairs)
    print(f"h={h} theta1={q} u={','.join(map(str,u))} R3,R4={','.join(map(str,R))}"
          f" W={dict(sorted(W.items()))} mu={mu} nu={nu} product_back={product_back}")

# Exact symbolic comparison for every power, not assuming its kernel is radial.
# P(i) averages over a uniform i-subset of the d=4t concatenated geodesic steps.
d, q, i = sp.symbols("d q i", positive=True, integer=True)
p3 = (q-2)/(2*q)
def P(j):
    return (j/d + p3*(2*j/d - 6*j*(j-1)/(d*(d-1))
                      + 4*j*(j-1)*(j-2)/(d*(d-1)*(d-2))))

bracket = 2*d/q - 1 + 2*d*(q-2)*(d-1-i)/(q*(d-2))
assert sp.cancel(P(d)-1) == 0
assert sp.cancel(P(i) - (i/d)**2 - i*(d-i)*bracket/(d**2*(d-1))) == 0
lower = (q*(d+2) + 2*d*(d-4))/(q*(d-2))
assert sp.cancel(bracket.subs(i, d-2) - lower) == 0
print("Bracket at i=d-2 (lower bound for all i<=d-2):", lower)
print("Bracket at i=d-1:", sp.factor(bracket.subs(i, d-1)))
for j in (d-1, d):
    gap = ((d-2)/j)**2*P(j) - P(d-2)
    print("t=q, j =", j, "comparison gap =", sp.factor(gap.subs(q, d/4)))
```

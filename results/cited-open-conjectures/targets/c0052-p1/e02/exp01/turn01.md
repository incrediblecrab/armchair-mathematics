```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb
from sympy import Poly, symbols

@cache
def E(A, r):
    # [u^r] U^a V^b W^c. Expand one factor by U_j = x_j + u U_k U_l.
    if r == 0:
        return {A: 1}
    if not any(A):
        return {}
    j = next(i for i in range(3) if A[i])
    D = tuple(v - (i == j) for i, v in enumerate(A))
    out = {tuple(v + (i == j) for i, v in enumerate(P)): w
           for P, w in E(D, r).items()}
    H = tuple(v + (i != j) for i, v in enumerate(D))
    for P, w in E(H, r - 1).items():
        out[P] = out.get(P, 0) + w
    return out

def prefix(pi):
    F, K = {(1, 0, 0): 1}, 1
    for r in pi:
        G = Counter()
        for A, w in F.items():
            for P, v in E(A, r).items():
                G[P] += w*v
        assert sum(G.values())*(2*r+K) == sum(F.values())*K*comb(2*r+K, r)
        F, K = G, K+r
    return F

@cache
def kernel(A, B, C):
    a, b, c = A
    H, K = B-a-b, C-a-c
    if min(H, K) < 0 or (H | K) & 1:
        return 0
    h, k = H//2, K//2
    num = comb(C+h-1, h)*comb(B+k-1, k)*(B*C-4*h*k)
    q, rem = divmod(num, B*C)
    assert rem == 0 and q >= 0
    return q

def slice0(F, R):
    N = 8+R
    return [sum(w*kernel(A, 2*j+1, N-2*j) for A, w in F.items())
            for j in range((N+1)//2)]

def at_minus_one(a):
    return sum(a[::2])-sum(a[1::2])

def remove_minus_one(a):
    q, n = a, 0
    while at_minus_one(q) == 0:
        b = [q[0]]
        for x in q[1:-1]:
            b.append(x-b[-1])
        assert b[-1] == q[-1]
        q, n = b, n+1
    assert q == q[::-1] and len(q) % 2 == 1
    return q, n

def certify_pairs(q, bits):
    # Each sign crossing in (-1,0) certifies two distinct roots by reciprocity.
    m = (len(q)-1)//2
    previous = 1 if at_minus_one(q) > 0 else -1
    changes = 0
    tail = q[-2::-1]
    for octave in range(1, 33):
        e = bits+octave
        for k in range((2 << bits)-1, (1 << bits)-1, -1):
            # Integer equal to (2^e)^deg(q) * q(-k/2^e).
            v, shift = q[-1], e
            for c in tail:
                v = -k*v + (c << shift)
                shift += e
            if v:
                s = 1 if v > 0 else -1
                changes += s != previous
                previous = s
        crossings = changes + (previous != 1)  # q(0)>0
        assert crossings <= m
        if crossings == m:
            return octave
    return None

t = symbols('t')
def sturm(a):
    p = Poly.from_list(a[::-1], t, domain='ZZ').sqf_part()
    chain = [p, p.diff()]
    while True:
        f, g = chain[-2:]
        r = f.prem(g)
        if r.is_zero:
            break
        # prem = LC(g)^(deg(f)-deg(g)+1) times the rational remainder.
        if g.LC() > 0 or (f.degree()-g.degree()+1) % 2 == 0:
            r = -r
        chain.append(r.primitive()[1])
    right = [1 if h.LC() > 0 else -1 for h in chain]
    left = [s*(-1)**h.degree() for s, h in zip(right, chain)]
    var = lambda v: sum(x != y for x, y in zip(v, v[1:]))
    return p.degree(), var(left), var(right)

def run():
    orders = sorted(set(permutations((4, 2, 1, 1))))
    assert len(orders) == 12
    mesh, mult, degrees = Counter(), Counter(), Counter()
    fallback = 0
    for pi in orders:
        F = prefix(pi)
        direct = [0]*12
        for A, w in F.items():
            for (x, y, z), v in E(A, 15).items():
                if x == 0:
                    assert y % 2 == 1 and x+y+z == 24
                    direct[y//2] += w*v
        for R in range(15, 128, 2):
            a = slice0(F, R)
            assert a == a[::-1] and a[0] > 0
            if R == 15:
                assert a == direct
            q, n = remove_minus_one(a)
            for bits in (5, 7):
                octave = certify_pairs(q, bits)
                if octave is not None:
                    mesh[bits, octave] += 1
                    break
            else:
                fallback += 1
                d, vl, vr = sturm(a)
                if vl-vr < d:
                    print("HIT: pi, R, i =", pi, R, 0)
                    print("coefficients ascending =", a)
                    print("square-free degree, V(-inf), V(+inf), real count =", d, vl, vr, vl-vr)
                    return
            mult[n] += 1
            degrees[len(a)-1] += 1
            if pi == orders[0] and R == 15:
                print("sample:", pi, R, a, "square-free Sturm (degree,V-,V+):", sturm(a), flush=True)
    print("full pass:", sum(degrees.values()), "cases; degrees", min(degrees), "to", max(degrees),
          "; total degree", sum(d*n for d,n in degrees.items()))
    print("multiplicity of -1 histogram:", dict(sorted(mult.items())))
    print("mesh (bits, last octave) histogram:", dict(sorted(mesh.items())), "Sturm fallbacks:", fallback)

run()
```

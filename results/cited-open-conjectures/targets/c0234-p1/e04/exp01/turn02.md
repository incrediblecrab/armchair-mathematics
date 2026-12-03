```python
from math import gcd
from itertools import combinations
import numpy as np
import sympy as sp

def shear_product(words, start, q):
    length, count = words.shape
    P = np.zeros((2, 2, length + 1, count), dtype=np.uint16)
    P[0, 0, 0] = P[1, 1, 0] = 1
    for i, w in enumerate(words):
        src = (start + i) % 2
        dst = 1 - src
        block = P[:, dst, 1:i+2]
        block[:] = (block + w * P[:, src, :i+1]) % q
    return P

def digits(index, length, base):
    return [(index // base**i) % base + 1 for i in reversed(range(length))]

def replay(q, w, k):
    L, R = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, x in enumerate(w):
        side = j % 2
        v, other = (R, L) if side else (L, R)
        vertices.append((side, tuple(v)))
        assert x % q
        v[0] = (v[0] + x) % q
        for i in range(2, k+1):
            rhs = R[0]*L[i-2] if i % 4 >= 2 else L[0]*R[i-2]
            v[i] = (rhs - other[i]) % q
            if i == 2 and not side:
                L[1] = L[2]
    assert not any(L + R)
    for j, (side, v) in enumerate(vertices):
        side2, u = vertices[(j+1) % len(w)]
        assert side != side2 and vertices[j-2] != vertices[j]
        l, r = (u, v) if side else (v, u)
        assert l[1] == l[2] and r[1] == 0
        assert all((l[i]+r[i]-(r[0]*l[i-2] if i%4 >= 2 else l[0]*r[i-2])) % q == 0
                   for i in range(2, k+1))
    assert len(set(vertices)) == len(w)
    return (k, len(set(vertices)), max(L+R))

def unrestricted(q, n, suffix_length):
    # Independent color scalings normalize the first two increments to 1.
    # All other increments are free. The coprime stride permutes prefix ranks.
    base = q-1
    a, b = n-suffix_length, suffix_length
    suffixes = np.asarray(digits(np.arange(base**b), b, base), dtype=np.uint16)
    S = shear_product(suffixes, a % 2, q)
    indices = np.arange(base**b)
    prefixes = base**(a-2)
    stride = max(1, prefixes*618034//1000000)
    while gcd(stride, prefixes) != 1:
        stride += 1
    for visit in range(prefixes):
        rank = visit*stride % prefixes
        prefix = [1, 1] + digits(rank, a-2, base)
        P = shear_product(np.array(prefix, dtype=np.uint16)[:, None], 0, q)[..., 0]
        for h in (range(1, q) if n%2 else [q-1]):
            ids = indices
            for degree in range(1 if n%2 else 2, n, 2):
                # Coefficient in B+hC (odd n) or A-D (even n) of P*S.
                resid = np.zeros(len(ids), dtype=np.uint16)
                for row, col, factor in ((0, n%2, 1), (1, 1-n%2, h)):
                    for j in range(max(0, degree-b), min(a, degree)+1):
                        for mid in (0, 1):
                            v = int(P[row, mid, j])*factor % q
                            if v:
                                resid += v*S[mid, col, degree-j, ids]
                ids = ids[resid % q == 0]
                if not len(ids):
                    break
            if not len(ids):
                continue
            half = prefix + suffixes[:, int(ids[0])].astype(int).tolist()
            W = shear_product(np.array(half, dtype=np.uint16)[:, None], 0, q)[..., 0]
            poly = (W[0, n%2] + h*W[1, 1-n%2]) % q
            assert not poly[:-1].any() and int(poly[-1]) != 0
            tail = ([x*(h if i%2 else pow(h, -1, q)) % q for i,x in enumerate(half)]
                    if n%2 else [-x % q for x in half])
            cert = [replay(q, half+tail, k) for k in (2*n-5, 2*n-4)]
            return dict(q=q, n=n, prefixes_visited=visit+1, half=half, tail=tail,
                        h=h, residual_polynomial={n:int(poly[-1])},
                        k_distinct_finalmax=cert)
    raise RuntimeError(f"No normalized half-word at {(q,n)}")

for q, n, b in ((5,12,6), (7,12,6), (5,21,8)):
    print("Unrestricted fallback:", unrestricted(q,n,b), flush=True)

# Check the algebraic identities needed to interpret the finite exceptional list.
X, t = sp.symbols("X t")
T = lambda z: sp.Matrix([[X,z],[1,0]])
S = sp.Matrix([[X,1],[1,-X]])
block = T(-1-t)*T(t)*T(1)
assert (block*S - S*sp.Matrix([[X**3,t],[-1-t,0]])).applyfunc(sp.expand) == sp.zeros(2)

d = (1+t)/(t-1)
x = t/(1+t)
B, D = 1+t, 1+2/t
v = 2*B**2/(2-t**2)
families = [
    ("m4 odd", [1,t,-t*d,d], 0),
    ("m4 char2", [1,1,1,1], 2),
    ("m5 arbitrary", [1,t,-t,x,-1-x], 0),
    ("m7 odd", [1,B,-B*D,D,1,v,-1-v], 0),
    ("m7 char2", [1,t,t,1+t,1,t**3,1+t+t**3], 2),
]
for label, z, p in families:
    n = len(z)
    residual = []
    for j in range(1, n//2+1):
        f = sum(sp.prod(z[i] for i in u) for u in combinations(range(n),j)
                if all((i+1)%n not in u for i in u))
        f = sp.cancel(f)
        if p:
            f = sp.Poly(f, t, modulus=p).as_expr()
        residual.append(f)
    assert not any(residual)
    print(label, "nonleading matching sums:", residual)

for m in (4,5,7):
    loss = m*((m-1)//2)
    # Once (q-2-loss)^2 > (m-1)^2 q above the larger real root,
    # no characteristic or congruence class can give another exception.
    Q = 3+loss
    while (Q-2-loss)**2 <= (m-1)**2 * Q:
        Q += 1
    exceptions = []
    for q in range(4,Q):
        if len(sp.factorint(q)) != 1:
            continue
        d = gcd(m,q-1)
        if q-2-loss <= 0 or (q-2-loss)**2 <= (d-1)**2*q:
            exceptions.append(q)
    print("m",m,"uniform cutoff",Q,"all prime powers needing separate checks",exceptions)
```

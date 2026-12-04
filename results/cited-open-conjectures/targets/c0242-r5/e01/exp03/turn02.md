```python
import numpy as np
from math import comb
from fractions import Fraction
from sympy import nextprime

C = 1024
H = C + 1
X = np.arange(H, dtype=np.int32)
X *= X + 1
P = int(nextprime(2*C + 1))

def tables(p):
    r = np.arange(p, dtype=np.int32)
    inv = np.array([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.int32)
    W = np.empty((H, p), dtype=np.int32)
    W[0] = 1
    for j in range(C):
        den = (r+j+2) % p
        w = W[j] * ((2*j+3)*int(inv[2*j+1]) % p) % p
        w = (w * ((r-j) % p) % p) * inv[den] % p
        # Restart the normalization at a zero or pole. A solution cannot
        # cross it: p>2C+1 gives at most one such factor in the whole product,
        # and p divides none of U,V,2a+1,2c+1.
        w[(den == 0) | (r == j)] = 2*j+3
        W[j+1] = w
    return W.T.copy(), inv

def first_sieve():
    W, inv = tables(P)
    xc = np.full(P, -1, dtype=np.int32)
    xc[X % P] = np.arange(H, dtype=np.int32)
    assert np.count_nonzero(xc >= 0) == H
    aa, bb = np.triu_indices(C, 1)
    take = ((bb-aa) & 1) != 0
    a, b = aa[take].astype(np.int32), bb[take].astype(np.int32)
    x = X % P
    out = []
    for r, w in enumerate(W):
        cut = min(r, P-2-r)
        wx = w*x % P
        D = (w[b]-w[a]) % P
        # E_c=E_b-E_a, x_c E_c=x_b E_b-x_a E_a. Each residue
        # of x_c corresponds to at most one index c in the search.
        c = xc[((wx[b]-wx[a])*inv[D]) % P]
        ok = (c > b) & (((c-b) & 1) != 0) & (w[c] == D)
        if 0 <= cut < C:
            ok &= (a > cut) | (c <= cut)
        if np.any(ok):
            out.append((a[ok]*H+b[ok])*H+c[ok])
    return np.unique(np.concatenate(out)) if out else np.array([], dtype=np.int32)

def decode(keys):
    return keys//(H*H), (keys//H) % H, keys % H

def resieve(keys, p):
    if not len(keys):
        return keys
    W, _ = tables(p)
    a, b, c = decode(keys)
    U, V = (X[b]-X[a]) % p, (X[c]-X[b]) % p
    T = (U+V) % p
    ok = np.zeros(len(a), dtype=bool)
    for r, w in enumerate(W):
        cut = min(r, p-2-r)
        wa = w[a]
        ok |= (((a > cut) | (c <= cut))
               & ((V*w[c]-U*wa) % p == 0)
               & ((V*w[b]-T*wa) % p == 0))
    return keys[ok]

def residual(m, a, v, num, den):
    g = v-a
    return ((2*v+1)*den*comb(m-a, g)
            - (2*a+1)*num*comb(m+v+1, g))

def certify(n, a, b, c, even):
    m = n//2
    offsets = (a,a+1,b,b+1,c,c+1) if even else (a,b,c)
    layers = sorted({k for u in offsets for k in (m-u, n-(m-u))})
    assert len(layers) == 2*len(offsets) < n+1
    # Divide each paper moment (centered coordinate) by
    # (-1)^(m-a)*binom(n,m-a), avoiding a binomial of size exponential in n.
    weights = [(u, (-1)**((u-a) % 2)*Fraction(comb(m-a,u-a),comb(n-m+u,u-a)))
               for u in offsets]
    moments = [sum(w*(n-2*(m-u))**j*(1+(-1)**((n+j) % 2))
                   for u,w in weights) for j in range(6)]
    deficit = next(j for j,v in enumerate(moments) if v)
    assert deficit == (4 if even else 5)
    print("CERTIFIED n,layers,deficit,normalized centered moments:",
          n, layers, deficit, moments[:deficit+1], flush=True)

total = sum(((b+1)//2)*((C-b+1)//2) for b in range(1,C))
print("All odd-gap triples with c <=", C, ":", total, "; no upper bound on m.", flush=True)
keys = first_sieve()
print("Survive p =", P, ":", len(keys), flush=True)

# Compare the reconstruction of c with direct cross products on a small box.
small = np.array([(a*H+b)*H+c for c in range(2,17)
                  for b in range(c-1,0,-2) for a in range(b-1,-1,-2)], dtype=np.int32)
assert np.array_equal(np.sort(resieve(small,P)), keys[keys % H <= 16])

p = P
for _ in range(4):
    if not len(keys):
        break
    p = int(nextprime(p))
    keys = resieve(keys, p)
    print("Also survive p =", p, ":", len(keys), flush=True)

integer_first = []
hits = []
for k in keys.tolist():
    a, b, c = k//(H*H), (k//H) % H, k % H
    U, V = (b-a)*(b+a+1), (c-b)*(c+b+1)
    if U*(2*a+1) >= V*(2*c+1):
        continue
    lo = max(c,4096)
    hi = lo
    while residual(hi,a,c,U,V) < 0:
        lo, hi = hi+1, 2*hi
    while lo < hi:
        mid = (lo+hi)//2
        if residual(mid,a,c,U,V) < 0:
            lo = mid+1
        else:
            hi = mid
    m = lo
    if residual(m,a,c,U,V) != 0:
        continue
    integer_first.append((m,a,b,c))
    if residual(m,a,b,U+V,V) != 0:
        continue
    hits.append((m,a,b,c))
    certify(2*m+1,a,b,c,False)
    if 2*m > 8192 and a >= 1 and c < m and min(b-a,c-b) >= 3:
        certify(2*m,a,b,c,True)

print("Integer first equalities among final modular survivors:", len(integer_first), integer_first[:12])
print("Simultaneous exact solutions:", hits)
```

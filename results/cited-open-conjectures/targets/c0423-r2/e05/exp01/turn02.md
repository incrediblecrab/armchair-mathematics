```python
from collections import defaultdict
from itertools import product
from math import comb, isqrt
import numpy as np
from sympy import primerange

axes = np.array([(1, y, z) for y, z in product((1, -1), repeat=2)], dtype=np.int64)
I = np.eye(3, dtype=np.int64)

def rotations(p):
    # Enumerate q=(a,b,c,d)/2 in the Hurwitz order, N(q)=p, modulo q ~ -q.
    D = defaultdict(list)
    R = range(-isqrt(4*p), isqrt(4*p)+1)
    for x, y in product(R, repeat=2):
        s = x*x + y*y
        if s <= 4*p:
            D[s].append((x, y))
    qs = [u+v for s in list(D) for u in D[s] for v in D.get(4*p-s, ())
          if u+v > (0, 0, 0, 0)]
    assert len(qs) == 12*(p+1)
    a, b, c, d = np.array(qs, dtype=np.int64).T
    assert np.all((a-b)%2 == 0) and np.all((a-c)%2 == 0) and np.all((a-d)%2 == 0)
    T = np.stack((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c),
                  2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b),
                  2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d), axis=1)
    assert np.all(T % 4 == 0)
    M = (T//4).reshape(-1, 3, 3)
    assert np.all(M.transpose(0, 2, 1) @ M == p*p*I)
    return M

def scan(p):
    M = rotations(p)
    T = M % p
    k = np.arange(len(M))
    row = T[k, (T != 0).any(axis=2).argmax(axis=1)]
    j = (row != 0).argmax(axis=1)
    pivot = row[k, j]
    assert np.all(pivot != 0)
    inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)])
    normal = row * inv[pivot, None] % p
    coeff = T.transpose(0, 2, 1)[k, j]
    assert np.array_equal(T, coeff[:, :, None]*normal[:, None, :] % p)
    lines, idx, rev, counts = np.unique(normal, axis=0, return_index=True,
                                         return_inverse=True, return_counts=True)
    rev = rev.reshape(-1)
    assert len(lines) == p+1 and np.all(counts == 12)
    assert np.all((lines*lines).sum(axis=1) % p == 0)

    # For synchronized input b, the output at 5 is 2*u5, at 3 it is +/-u3.
    y = (M @ axes.T).transpose(0, 2, 1)
    u5, u3 = y*pow(p, -1, 5) % 5, y*pow(p, -1, 3) % 3
    c = np.where(u5 == 1, 1, -1)
    stays = (((u5 == 1) | (u5 == 4)).all(axis=2)
             & (((u3-c) % 3 == 0).all(axis=2) | ((u3+c) % 3 == 0).all(axis=2)))
    rejects = ~stays
    assert np.array_equal(rejects, rejects[idx][rev])
    good = rejects[idx]
    # Compare rejecting ALL four axes to choosing a rotation for the actual input axis.
    use = np.column_stack((np.ones(p+1, dtype=bool), good.all(axis=1), good))
    missing = (p+1) - use.sum(axis=0)
    assert np.all(missing[2:] == missing[2])

    # Exhaust every nonzero vector up to scalar. Both the kernel tests and
    # chi(-norm) are invariant under scaling in F_p^*.
    P = np.array([(1,x,z) for x,z in product(range(p), repeat=2)]
                 + [(0,1,z) for z in range(p)] + [(0,0,1)], dtype=np.int32)
    L = lines.astype(np.int32)
    chi = np.full(p, -1, dtype=np.int8)
    chi[[x*x % p for x in range(1,p)]] = 1
    chi[0] = 0
    missed = np.zeros((3, use.shape[1]), dtype=np.int64)
    for start in range(0, len(P), 1024):
        V = P[start:start+1024]
        symbol = chi[-(V*V).sum(axis=1) % p]
        incidence = (V @ L.T) % p == 0
        hits = incidence.astype(np.int16) @ use.astype(np.int16)
        assert np.array_equal(hits[:,0], symbol+1)
        for h in (-1, 0, 1):
            missed[h+1] += (hits[symbol == h] == 0).sum(axis=0)
    assert np.all(missed[0] == p*(p-1)//2)
    assert np.array_equal(missed[1], missing)
    assert missed[2].tolist() == [comb(int(m), 2) for m in missing]
    return int(missing[1]), int(missing[2]), missed[:,1].tolist(), missed[:,2].tolist()

results = {p: scan(p) for p in map(int, primerange(7, 200))}
print("p : missing kernel planes (universal rejection, fixed input axis)")
print(" ".join(f"{p}:{a},{b}" for p,(a,b,_,_) in results.items()))
for i, mode in enumerate(("universal", "axis-specific")):
    for row, symbol in ((1, 0), (2, +1)):
        print(mode, "complete for chi(-t) =", symbol, ":",
              [p for p, r in results.items() if r[2+i][row] == 0])
print("Certificates for all axis-specific exclusions:")
for p, (a,b,mu,mf) in results.items():
    if 0 in mf[1:]:
        print("p", p, "projective misses for symbols (-1,0,+1):",
              "universal", mu, "axis-specific", mf)
```

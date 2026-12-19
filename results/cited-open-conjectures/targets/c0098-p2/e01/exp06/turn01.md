```python
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np
from sympy import primerange, primitive_root

def field(p):
    N = p*p + p + 1
    M = (p-1)*N
    c = int(primitive_root(p))
    powers = np.empty(M, dtype=np.int64)
    for a in range(p):
        for b in range(p):
            # X^3 = a X^2 + b X + c. A cycle of length M visits every nonzero vector.
            x, y, z = 1, 0, 0
            for j in range(M):
                powers[j] = x + p*y + p*p*z
                x, y, z = c*z % p, (x+b*z) % p, (y+a*z) % p
                if (x,y,z) == (1,0,0):
                    break
            if j+1 == M and (x,y,z) == (1,0,0):
                logdir = np.full(M+1, -1, dtype=np.int64)
                logdir[powers] = np.arange(M) % N
                assert np.all(logdir[1:] >= 0)
                minus_one = powers + np.where(powers % p == 0, p-1, -1)
                return (a,b,c), powers, logdir, logdir[minus_one]
    raise ArithmeticError("primitive cubic not found")

def direct(k, e):
    h = (p-1)//k
    def coords(v):
        v = int(v)
        return (v % p, v//p % p, v//(p*p))
    S = [(0,0,0)] + [coords(P[(i*e+j*k*N) % M])
                       for i in range(k) for j in range(h)]
    assert len(set(S)) == p
    u, v = S[1+h], S[1+2*h]
    det = (u[1]*v[2] - u[2]*v[1]) % p
    assert det != 0
    directions = set()
    for x, y in combinations(S, 2):
        w = tuple((b-a) % p for a,b in zip(x,y))
        inv = pow(next(t for t in w if t), -1, p)
        directions.add(tuple(t*inv % p for t in w))
    groups = Counter(int(logdir[x+p*y+p*p*z]) % gcd(e,N)
                     for x,y,z in directions)
    return S, directions, det, dict(sorted(Counter(groups.values()).items()))

def merged(exponents, n, gaps, offsets, lengths, inv):
    g = N//n
    C = minusdir[(exponents[:,None]*gaps + offsets) % M]
    C[:,0] = 0  # radial run starts at delta(1)
    assert np.all(C >= 0)
    # C mod g identifies the coset of <beta>; in phase coordinates beta adds 1.
    base = (C % g)*n
    phase = (C//g * inv[(exponents//g) % n][:,None]) % n
    start = base + phase
    end = start + lengths
    boundary = base + n
    starts = np.concatenate((start, base), axis=1)
    ends = np.concatenate((np.minimum(end, boundary),
                           base + np.maximum(end-boundary, 0)), axis=1)
    order = np.argsort(starts, axis=1)
    starts = np.take_along_axis(starts, order, axis=1)
    ends = np.take_along_axis(ends, order, axis=1)
    previous = np.maximum.accumulate(ends, axis=1)[:,:-1]
    return (ends[:,0]-starts[:,0] +
            np.maximum(0, ends[:,1:]-np.maximum(starts[:,1:], previous)).sum(axis=1))

for p in map(int, primerange(5, 62)):
    N = p*p+p+1
    M = (p-1)*N
    poly, P, logdir, minusdir = field(p)
    minima = {}
    classes = reps = 0
    target = Counter()
    for k in range(3,p):
        if (p-1) % k:
            continue
        h = (p-1)//k
        m = k*N  # theta = X^e; multiplying theta by H does not change S.
        E = np.arange(m, dtype=np.int64)
        orders = N//np.gcd(E,N)
        keep = orders >= k
        classes += int(keep.sum())
        # Frobenius is linear; inversion reverses the packets up to common scaling.
        for s in (p, p*p, -1, -p, -p*p):
            keep &= E <= (s*E) % m
        E, orders = E[keep], orders[keep]
        reps += len(E)
        gaps = np.r_[0, np.repeat(np.arange(1,k),h)]
        offsets = np.r_[0, np.tile(m*np.arange(h), k-1)]
        lengths = k-gaps
        best = (N+1,0,0)
        for nn in np.unique(orders):
            n = int(nn)
            es = E[orders == n]
            inv = np.array([pow(t,-1,n) if gcd(t,n)==1 else 0 for t in range(n)])
            for j in range(0,len(es),512):
                batch = es[j:j+512]
                D = merged(batch,n,gaps,offsets,lengths,inv)
                t = int(np.argmin(D))
                record = (int(D[t]), n, int(batch[t]))
                best = min(best, record)
                if record[0] <= p:
                    S, dirs, det, occ = direct(k,record[2])
                    assert len(dirs) == record[0]
                    print("COUNTEREXAMPLE p,k,n,e,cubic(a,b,c),det,D:",
                          p,k,n,record[2],poly,det,len(dirs))
                    print("points:",S,"normalized directions:",sorted(dirs),flush=True)
                    raise SystemExit
                if (p,k,n) == (37,6,7):
                    for e,d in zip(map(int,batch),map(int,D)):
                        orbit = {(s*e)%m for s in (1,p,p*p,-1,-p,-p*p)}
                        S, dirs, det, occ = direct(k,e)
                        assert len(dirs) == d
                        target[d] += len(orbit)
                        print("37/6/7: cubic(a,b,c), e, theta, det, D, "
                              "coset-size histogram, multiplicity:",
                              poly,e,S[1+h],det,d,occ,len(orbit))
        minima[k] = best
        assert len(direct(k,best[2])[1]) == best[0]
    print("p =",p,"theta/H classes =",classes,"symmetry reps =",reps,
          "exact min D by k =", {k:r[0] for k,r in minima.items()},flush=True)
    if target:
        print("37/6/7 exact D histogram over all lifts modulo H:",sorted(target.items()),
              flush=True)
```

```python
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm, isqrt
import numpy as np

P = 65537

@lru_cache(None)
def comp(t, n=4):
    if n == 1:
        return ((t,),)
    return tuple((i,) + z for i in range(t + 1) for z in comp(t - i, n - 1))

def feasible(k, v, r):
    return all(kj or vj <= rj for kj, vj, rj in zip(k, v, r))

def bump(x, j, s):
    return x[:j] + (x[j] + s,) + x[j+1:]

def stack(r, K, b):
    cols = [(k, v) for k in comp(K) for v in comp(b) if feasible(k, v, r)]
    ci = {z:i for i,z in enumerate(cols)}
    labels, hits = [], []
    for s in range(1, K+1):
        for h in range(b+1):
            for a in comp(K-s):
                for u in comp(b-h):
                    if feasible(a, u, r):
                        labels.append((s,h,a,u))
                        hits.append(tuple(ci[bump(a,j,s), bump(u,j,h)] for j in range(4)))
    return cols, labels, hits

def echelon(labels, hits, r, q):
    E, witness = {}, []
    for i, ((s,h,a,u), J) in enumerate(zip(labels, hits)):
        z = {c:(1 + q*(r[j] + 11*a[j])) % P for j,c in enumerate(J)}
        z = {c:t for c,t in z.items() if t}
        while z:
            c = min(z)
            t = z[c]
            if c not in E:
                it = pow(t, -1, P)
                E[c] = {d:(x*it) % P for d,x in z.items()}
                witness.append((i,c,t))
                break
            for d,x in E[c].items():
                y = (z.get(d,0) - t*x) % P
                if y:
                    z[d] = y
                else:
                    z.pop(d, None)
    return E, witness

@lru_cache(None)
def reconstruct(x):
    if not x:
        return Fraction(0)
    a, b, d, e = P, x, 0, 1
    bound = isqrt(P//2)
    while b > bound:
        k = a//b
        a,b,d,e = b,a-k*b,e,d-k*e
    if not e or abs(e)>bound or gcd(b,e)!=1:
        raise ArithmeticError(("rational reconstruction failed", x))
    return Fraction(b,e)

def exact_class_kernel(n, hits, E):
    F = sorted(set(range(n)) - E.keys())
    V = np.zeros((n,len(F)), dtype=np.int64)
    V[F, np.arange(len(F))] = 1
    for c in sorted(E, reverse=True):
        J = [j for j in E[c] if j!=c]
        if J:
            V[c] = -(np.array([E[c][j] for j in J], dtype=np.int64) @ V[J]) % P
    Z = np.empty(V.shape, dtype=object)
    for t in range(len(F)):
        v = [reconstruct(int(x)) for x in V[:,t]]
        den = lcm(*(x.denominator for x in v))
        Z[:,t] = [x.numerator*(den//x.denominator) for x in v]
    H = np.array(hits)
    assert not np.any(sum(Z[H[:,j]] for j in range(4)))
    assert all(Z[f,t] != 0 and sum(x!=0 for x in Z[f])==1 for t,f in enumerate(F))
    return Z

for r in [(0,1,4,9), (3,4,7,9)]:
    for b in (2,3):
        for K in (4,5):
            C,L,H = stack(r,K,b)
            E,_ = echelon(L,H,r,0)
            Z = exact_class_kernel(len(C),H,E)
            R = len(E)  # modular minor lower bound; verified independent Q-kernel upper bound
            _, w = echelon(L,H,r,1)
            print("r,b,K =",r,b,K,"bidegree",(sum(r)+11*K-b,b),
                  "shape",(len(L),len(C)),"exact R",R,"nullity",Z.shape[1],
                  "rank(q=1 mod 65537)",len(w),flush=True)
            if len(w)>R:
                W = w[:R+1]
                det = 1
                for _,_,x in W:
                    det = det*x % P
                print("JUMP: zero-based rows", [i for i,_,_ in W],
                      "columns",[c for _,c,_ in W],"det mod 65537",det,flush=True)
                raise SystemExit
```

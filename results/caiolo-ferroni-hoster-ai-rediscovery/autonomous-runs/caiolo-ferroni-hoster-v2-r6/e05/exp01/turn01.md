```python
from functools import cache
from itertools import product, permutations
from fractions import Fraction
from math import comb
from collections import Counter
import numpy as np
import sympy as sp

ix = [tuple(i for i in range(4) if m >> i & 1) for m in range(16)]
subs = [tuple(j for j in range(16) if j & m == j) for m in range(16)]

def family(k, a, b):
    r = 3*k-1
    D = (r-1)//2
    edges = ((0,1,a), (1,2,b), (2,3,1), (3,0,1))
    p = [k*len(ix[m])-sum(w for i,j,w in edges if i in ix[m] and j in ix[m])
         for m in range(16)]
    assert p[15] >= r and p[7] == 3*k-a-b < r

    # Gamma vector of 1+x+...+x^h, centered at degree h/2.
    U = [tuple((-1)**j*comb(h-j,j) for j in range(h//2+1)) for h in range(r+1)]

    @cache
    def terms(I, s):
        # J indexes the whole blocks of a lower flat. On I\J its
        # partial counts are s_i. Hall's rank formula gives the strict
        # inequalities below: adding any missing element raises rank.
        sums = [sum(s[i] for i in ix[m]) for m in range(16)]
        out = []
        for J in subs[I]:
            K = I ^ J
            if all(sums[m] < p[J|m]-p[J] for m in subs[K] if m):
                u = sums[K]
                sj = tuple(s[i] if J >> i & 1 else 0 for i in range(4))
                out.append((J, sj, u, p[J]+u))
        return out

    def add(out, f, u, scale):
        for i, v in enumerate(f):
            if v:
                v *= scale
                for j, w in enumerate(u):
                    out[i+j] += v*w

    @cache
    def aug(I, t, s):
        # Coefficient of prod_{i in I} binom(n_i,s_i) for the augmented
        # dual gamma polynomial of the full I-block restriction + t coloops.
        h = p[I]+t
        if not h:
            return (1,)
        out = [0]*(h//2+1)
        for J, sj, u, h0 in terms(I,s):
            for v in range(t+1):
                d = h-h0-v
                if d:
                    assert d > 0
                    add(out, aug(J,u+v,sj), U[d], (-1)**(d+1)*comb(t,v))
        return tuple(out)

    raw = []
    for s in product(range(k), repeat=4):
        out = [0]*(D+1)
        for J, sj, u, h0 in terms(15,s):
            d = r-h0
            if d > 0:
                # Combining Props. 4.6 and 4.7 replaces U[d] by U[d-1]
                # in the last step. Only proper flats survive truncation.
                add(out, aug(J,u,sj), U[d-1], (-1)**(d+1))
        raw.append(out)
    aug.cache_clear()
    terms.cache_clear()
    A = np.array(raw, dtype=object).reshape((k,)*4+(D+1,))
    # Vandermonde: change binom(n_i,s_i) to binom(n_i-k,l_i).
    for i in range(4):
        B = np.moveaxis(A,i,0)
        C = np.empty_like(B)
        for l in range(k):
            C[l] = sum(comb(k,s-l)*B[s] for s in range(l,k))
        A = np.moveaxis(C,0,i)
    return A

def specialize(A, n):
    k = A.shape[0]
    for ni in n:
        A = np.tensordot(np.array([comb(ni-k,j) for j in range(k)],dtype=object),
                         A, axes=(0,0))
    return tuple(map(int,A))

def certificate(As):
    D = next(iter(As.values())).shape[-1]-1
    M = np.concatenate([A.reshape(-1,D+1) for A in As.values()])
    C = np.array([A[0,0,0,0] for A in As.values()],dtype=object)
    M = M[np.any(M != 0,axis=1)]

    def good_endpoint(j):
        return bool(np.all(M[:,j]>=0) and np.all(C[:,j]>0))

    def eval_scaled(B, t):
        z = B[:,-1].copy()
        den = 1
        for j in range(D-1,-1,-1):
            den *= t.denominator
            z = -t.numerator*z + den*B[:,j]
        return z

    if not (good_endpoint(0) and good_endpoint(D)):
        return None
    for refinement in (1,4,16):
        probes = []
        for e in range(-4*D-4,9):
            for m in range(refinement,2*refinement):
                t = Fraction(m,refinement)*Fraction(2)**e
                sign = (-1)**(len(probes)+1)
                if np.all(sign*eval_scaled(C,t)>0) and np.all(sign*eval_scaled(M,t)>=0):
                    probes.append(t)
                    if len(probes)==D-1:
                        return (tuple(str(-v) for v in probes), len(M),
                                tuple(int(min((-1)**i*eval_scaled(C,t)))
                                      for i,t in enumerate(probes,1)))
    return None

y = sp.Symbol("y")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),y,domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    signs = lambda v: [int(sp.sign(z)) for z in v if z]
    def var(v):
        s = signs(v)
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (P.degree(), Q.degree(), var([(-1)**z.degree()*z.LC() for z in seq]),
            var([z.eval(0) for z in seq]), var([z.LC() for z in seq]))

for k in (5,6,7):
    n0 = (k,)*4
    n1 = (k,2*k,4*k,8*k)
    ns = [n0]+list(permutations(n1))
    pairs = [(1,1),(2,1),(1,2),(2,2)]
    pairs += [(a,b) for a in range(1,k-1) for b in range(1,k-a)
              if (a,b) not in pairs]
    As = {ab: family(k,*ab) for ab in pairs}
    E = As[2,2]-As[2,1]-As[1,2]+As[1,1]
    mixed = [specialize(E,n) for n in ns]
    print("k, overlap pairs:",k,len(pairs), flush=True)
    print("mixed equal:",mixed[0],"\nmixed ordered unequal:",mixed[1], flush=True)
    print("nonzero mixed among 24 permutations:",sum(any(g) for g in mixed[1:]),
          "range of mixed constant:",(min(g[0] for g in mixed[1:]),max(g[0] for g in mixed[1:])),
          flush=True)
    cert = certificate(As)
    print("all-size certificate (interior probes, nonzero basis rows, minimum signed"
          " scaled constant-basis evaluations):",cert, flush=True)
    if k==5 or cert is None:
        counts = Counter()
        for ab,A in As.items():
            for n in ns:
                g = specialize(A,n)
                v = sturm(g)
                counts[v] += 1
                if v[2]-v[3] < v[1] or g[0] == 0:
                    print("inspect:",k,ab,n,g,v,flush=True)
            if ab==(2,2):
                print("G22 equal:",specialize(A,n0),"\nG22 ordered unequal:",specialize(A,n1),
                      flush=True)
        print("Sturm (deg,squarefree deg,V(-inf),V(0),V(+inf)):",dict(counts),flush=True)
```

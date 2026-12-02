```python
import os
import tempfile

source = r'''
from math import comb, factorial, lcm, prod
import numpy as np

def exact(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

def sample(x, K, idx, W, d, weights):
    r = len(K)
    N = K[-1] + r - 1
    H = lcm(*range(x + 1, x + N))
    hp = [(-H)**j for j in range(5)]
    E = [1, 0, 0, 0, 0]
    jets = [[1, 0, 0, 0, 0]]
    for n in range(1, N + 1):
        m = n - 1
        if m:
            t = H // (x + m)
            for j in range(min(4, m), 0, -1):
                E[j] += t * E[j-1]
        # H^p [a^p] P_n/(x)_n; h/(x+n-h) = (x+n)/(x+n-h) - 1.
        v = [E[j] * (x+n)**j for j in range(5)]
        jets.append([
            sum(comb(m-j, p-j)*hp[p-j]*v[j] for j in range(p+1))
            if p <= m else 0 for p in range(5)
        ])
    jets = np.array(jets, dtype=object)

    Y = [x + k for k in K]
    U = np.empty((r, r), dtype=object)
    U[0, :] = 1
    for i in range(1, r):
        U[i, :] = U[i-1, :] * np.array([y+i-1 for y in Y], dtype=object)

    # Invert U using Lagrange numerators in the rising-factorial basis.
    c = [1]
    for y in Y:
        c = [-y*c[0]] + [c[i-1]-(i+y)*c[i] for i in range(1,len(c))] + [c[-1]]
    T = []
    for y, w in zip(Y, weights):
        row = [0]*(r-1) + [1]
        for i in range(r-1, 0, -1):
            row[i-1] = c[i] + (i+y)*row[i]
        T.append([w*z for z in row])
    T = np.array(T, dtype=object)
    if x == 1:
        assert np.array_equal(T @ U, d*np.eye(r, dtype=object))

    def pair(A, B):
        return (A * B.T).sum()

    A, B, C = [T @ (U*jets[idx,p]) for p in (1,2,3)]
    tr4 = pair(T, U*jets[idx,4])
    AA = A @ A
    # n[z^n] log det, with a = d*H*z and constant matrix normalized to I.
    L = [0, A.trace(),
         2*d*B.trace() - AA.trace(),
         3*d*d*C.trace() - 3*d*pair(A,B) + pair(AA,A),
         4*d**3*tr4 - 4*d*d*pair(A,C) - 2*d*d*pair(B,B)
         + 4*d*pair(AA,B) - pair(AA,AA)]
    f = [1]
    tail = W
    out = []
    for p in range(1,5):
        f.append(exact(sum(L[j]*f[p-j] for j in range(1,p+1)), p))
        tail *= prod(range(x, x+K[-p]))
        out.append(exact(tail*f[p], (d*H)**p))
    return out

def evaluate(c, x):
    v = 0
    for a in reversed(c):
        v = x*v + a
    return v

def interpolate(vals, degree):
    v = vals[:degree+1]
    newton = []
    for j in range(degree+1):
        newton.append(exact(v[0], factorial(j)))
        v = [b-a for a,b in zip(v,v[1:])]
    c = [newton[-1]]
    for j in range(degree-1,-1,-1):
        t = j+1
        c = [newton[j]-t*c[0]] + [c[i-1]-t*c[i] for i in range(1,len(c))] + [c[-1]]
    assert evaluate(c, degree+2) == vals[degree+1]
    return c

def direct_check(K, x, layers, W):
    # Independent check at an unused x: original product, no jet normalization.
    r = len(K)
    t = 1000000007
    m = t**5
    P = [1]
    for n in range(1,K[-1]+r):
        v = x
        for h in range(1,n):
            v = v*(x+h*t+n-h) % m
        P.append(v)
    M = [[P[i+k] for k in K] for i in range(r)]
    det = 1
    for i in range(r):
        pivot = M[i][i]
        det = det*pivot % m
        inv = pow(pivot,-1,m)
        for j in range(i+1,r):
            v = M[j][i]*inv % m
            for k in range(i+1,r):
                M[j][k] = (M[j][k]-v*M[i][k]) % m
    pred = W*prod(prod(range(x,x+k)) for k in K)
    pred += sum(t**p*evaluate(c,x) for p,c in enumerate(layers,1))
    assert pred % m == det

def batch(r, k):
    R = r*(r-1)//2
    for s in (0,1):
        for g in (r,2*r):
            K = tuple(s+j+g*(j>=k) for j in range(r))
            idx = np.arange(r)[:,None] + np.array(K)[None,:]
            W = prod(K[j]-K[i] for j in range(r) for i in range(j))
            den = [prod(v-w for w in K if w != v) for v in K]
            d = lcm(*den)
            weights = [exact(d,v) for v in den]
            deg = [sum(K[-p:]) for p in range(1,5)]
            vals = list(zip(*(sample(x,K,idx,W,d,weights) for x in range(1,deg[-1]+3))))
            layers = []
            stats = []
            for p in range(1,5):
                c = interpolate(vals[p-1], deg[p-1])
                for n in K[:-p]:
                    for h in range(n):
                        c = [h*c[0]] + [c[j-1]+h*c[j] for j in range(1,len(c))] + [c[-1]]
                assert len(c) == sum(K)+1 and c[-1] == W*comb(R,p)
                layers.append(c)
                pos = [i for i,v in enumerate(c) if v > 0]
                neg = [i for i,v in enumerate(c) if v < 0]
                stats.append((len(pos),len(c)-len(pos)-len(neg),len(neg),min(pos),max(pos)))
                if neg:
                    u = neg[0]
                    print("CANDIDATE", "I",tuple(range(r)),"K",K,
                          "(u,p,q)",(u,p,R+sum(K)-u-p),"coefficient",c[u],flush=True)
            direct_check(K, deg[-1]+5, layers, W)
            print("r,k,s,g", (r,k,s,g), "per p=1..4 (positive,zero,negative,first+,last+)",
                  stats, flush=True)
            if s == 0 and g == 2*r:
                u = sum(K)-7
                print("sample (u,p,q), coefficient", (u,4,R+sum(K)-u-4),
                      layers[3][u], flush=True)
'''
with tempfile.NamedTemporaryFile(mode="w", dir=".", prefix="sgs_layers_", suffix=".py", delete=False) as f:
    f.write(source)
    helper = os.path.abspath(f.name)
print("Reusable batch helper:", helper, flush=True)
exec(compile(source, helper, "exec"))
batch(12, 1)
```

```python
from collections import Counter
import sympy as sp

q, x = sp.symbols("q x")  # x = q**N
def Q(p, s):
    return (1 - x**p * q**s) / (1 - q)

def symbolic_term(i, j):
    return sp.cancel(
        q**j * Q(0, i+1)*Q(2, 3-i)*Q(0, j+1)*Q(1, 1-j)
        * Q(2, 5+j)*Q(3, 5-i)
        / (Q(2, 3)*Q(1, 1)*Q(3, 5)*Q(2, 5-i+j)*Q(2, 3-i+j))
    )

S = [sp.factor(sum(symbolic_term(e-j, j) for j in range(e+1)))
     for e in range(3)]
R = sp.factor(sp.cancel(S[2] - (1+q)*S[1] + q*S[0]))
print("Exact six-term residual C/(q^N L), with x=q^N:", R, flush=True)

def mul_qint(v, r):
    assert r >= 1
    w = []
    acc = 0
    for d, z in enumerate(v):
        acc += z
        if d >= r:
            acc -= v[d-r]
        w.append(acc)
    return w

def div_qint(v, r):
    assert r >= 1
    w = []
    for d, z in enumerate(v):
        w.append(z - (v[d-1] if d else 0) + (w[d-r] if d >= r else 0))
    return w

tot = Counter()
for N in range(2, 33):
    a, b, g = 3*N+2, N, 2*N+2
    cells = [a-j+2*(1+(j<=b)) for j in range(1,a+1)]
    cells += [b-j+2 for j in range(1,b+1)]
    H = sum(r-1 for r in cells)
    L = [1] + [0]*H
    for r in cells:
        L = mul_qint(L, r)

    layers = []
    for e in range(3):
        layer = [0]*(H+1)
        for j in range(e+1):
            i = e-j
            v = L
            for r in (i+1, g-i+1, j+1, b-j+1, g+j+3, a-i+3):
                v = mul_qint(v, r)
            for r in (g+1, b+1, a+3, g-i+j+3, g-i+j+1):
                v = div_qint(v, r)
            for d in range(j, H+1):
                layer[d] += v[d-j]
        layers.append(layer)
    U = layers[2]
    V = mul_qint(layers[1], 2)
    W = [0]+layers[0][:-1]
    F = [u-v+w for u,v,w in zip(U,V,W)]
    C = [0]*N + F
    assert not any(C[H+1:]) and C[:H+1] == C[H::-1]
    stable = lambda D: (L[D-2] if D>=2 else 0) - (L[D-5] if D>=5 else 0)
    assert all(F[D] == stable(D) for D in range(N-1))
    first_diff = next((D for D in range(H+1) if F[D] != stable(D)), None)
    support = [d for d in range(H+1) if C[d]]
    tot["positive"] += sum(z>0 for z in C[:H+1])
    tot["zero"] += sum(z==0 for z in C[:H+1])
    tot["negative"] += sum(z<0 for z in C[:H+1])
    tot["internal zeros"] += sum(C[d]==0 for d in range(support[0],support[-1]+1))
    if min(C) < 0:
        d = next(d for d,z in enumerate(C) if z<0)
        print("NEGATIVE", N, d, C[d], flush=True)
    if N in (2,3,4,8,16,32):
        print("N,H,support,first D differing from stable formula:",
              N,H,(support[0],support[-1]),first_diff,
              "; (U,V,W,net) at D=1,2,3:",
              [(U[d],V[d],W[d],F[d]) for d in (1,2,3)], flush=True)
print("All degrees 0..H, N=2..32:", dict(tot))
```

```python
import sympy as s
from math import comb
from collections import defaultdict

a,b,c,d,e,f = A = s.symbols("a b c d e f", real=True)
K = ((1,0,0),(0,2,0),(0,0,3))
U = ((0,a,b),(c,0,d),(e,f,0))
D = [{}]
for k,v in zip(K,U):
    for sign in (-1,1):
        D[0][tuple(sign*x for x in k)] = tuple(sign*s.S(x)/2 for x in v)
for n in range(3):
    R = defaultdict(lambda: [0]*3)
    for j in range(n+1):
        for l,v in D[j].items():
            for m,w in D[n-j].items():
                k = tuple(x+y for x,y in zip(l,m))
                z = -comb(n,j)*sum(x*y for x,y in zip(k,v))
                for i in range(3):
                    R[k][i] += z*w[i]
    H = {}
    for k,v in R.items():
        if not any(k): continue
        p = sum(x*y for x,y in zip(k,v))/s.Integer(sum(x*x for x in k))
        w = tuple(s.expand(x-y*p) for x,y in zip(v,k))
        if any(w): H[k] = w
    D.append(H)

T = []
for i,k in enumerate(K):
    q = tuple(2*x for x in k)
    w = tuple(s.factor(2*x) for x in D[3][q])
    print("third derivative, doubled sine",q,w)
    T.extend(w[j] for j in range(3) if j!=i)
M = s.Matrix([[s.degree(v,x) for x in A] for v in T])
print("absolute cubic-packet map exponent matrix:", M.tolist())
print("spectrum", M.eigenvals())
print("left obstructions to fixed magnitude shape", (M-s.eye(6)).T.nullspace())

for n,F in enumerate(D):
    g = s.factor(sum(k[0]*v[2] for k,v in F.items()))
    print("D_t^%d D_1 u_3 ="%n,g)
    if n: print("  no initial entry (b=0):",s.factor(g.subs(b,0)))
```

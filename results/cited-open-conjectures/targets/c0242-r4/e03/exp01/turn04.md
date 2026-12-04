```python
from math import prod
from itertools import combinations
import sympy as sp

d,r = sp.symbols("d r")
for bridge in range(3):
    # Four unit gaps and one arbitrary positive gap d, up to reversal.
    s = [i + (d-1 if i>bridge else 0) for i in range(6)]
    h = [prod((x-y if j<i else y-x) for j,y in enumerate(s) if j!=i)
         for i,x in enumerate(s)]
    I = [i for i in range(5) if i!=bridge]
    # The affine function is normalized to L(0)=1, and r=0 is allowed.
    # alpha=A+1, N=n+1: (alpha+s_i)/N=z_i on every unit gap.
    z = []
    for i in I:
        x = s[i]
        p = h[i]*(1+r*(x+1))
        q = h[i+1]*(1+r*x)
        z.append(sp.fraction(sp.cancel(q/(p+q))))
    E = []
    for i,j,k in combinations(range(4),3):
        a,b,c = (s[I[t]] for t in (i,j,k))
        (u,U),(v,V),(w,W) = (z[t] for t in (i,j,k))
        e = (c-b)*u*V*W + (a-c)*v*U*W + (b-a)*w*U*V
        E.append(sp.Poly(e,r,d,domain=sp.ZZ).primitive()[1])
    G = E[0]
    for e in E[1:]:
        G = G.gcd(e)
    print("bridge",bridge,"shared slope-equation components:",sp.factor(G.as_expr()),flush=True)
    reduced = [e.exquo(G) for e in E]
    H = sp.Poly(0,d,domain=sp.ZZ)
    for i,j in combinations(range(4),2):
        R = reduced[i].resultant(reduced[j])
        if not R.is_zero:
            H = H.gcd(R)
    print("residual projected gcd:",sp.factor(H.primitive()[1].as_expr()) if H else "zero",
          flush=True)
    print("integer d >= 1 in residual projection:",
          [x for x in H.ground_roots() if x.is_Integer and x>=1] if H else "pending",flush=True)
    print("reduced unit-gap fractions z:",[(sp.factor(a),sp.factor(b)) for a,b in z],flush=True)
```

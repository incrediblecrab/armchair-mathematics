```python
from functools import cache
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

B, q, t = ring("q,t", ZZ)
a, b, c = 1-t, 1-q*t**2, 1-q**2*t**3
u = 1+q*t+(q*t)**2

def attached(tau, m):
    w = tau[0]
    if w == 3:
        clear = 1-q*t
        corners = {
            3: (q-t)**2*a**3*(1+t)*b*(1-q**3*t),
            2: (1+q)**2*(q-t)**2*a**3*b**2,
        }
        extra = (q-t)*a**2*(1-q*t)*(1+q*t)*b
        easy = q*(q-t)**2*(q-t**4)*a**3*(1+t)**2*b
        order = 7
    else:
        clear = B.one
        corners = {
            4: (q-t)*a**4*(1+t)*b*(1-q*t**3)*(1-q**2*t)**2*(1+q**2*t)*c,
            3: (q-t)**2*a**4*(1+t)*b**2*c*(1-q**3*t)*u,
            2: (1+q)**2*(q-t)**2*a**4*b**3*c*u,
        }
        extra = a**3*(1-q*t)**3*(1+q*t)*b**2*c*u
        easy = q*(q-t)*(q-t**6)*a**5*(1+t)*b*c
        order = 9
    Z = {s:t**(m+sum(row >= s for row in tau)) for s in range(1,w+1)}
    top = {s:q**s-Z[s] for s in Z}
    N = sum(C*(q**j-q*Z[j])*prod(top[s] for s in Z if s != j)
            for j,C in corners.items()) - clear*q*a*extra*prod(top.values())
    P = N.exquo(clear)
    core = P.exquo(easy)
    assert clear*easy*core == N
    H = sum(tau)+1+w
    return (core,H-order), (P,H)

def certify(P,h):
    layers = [(i,j,int(v)) for (i,j),v in P.items()]
    U,V = max(i for i,j,v in layers), max(j for i,j,v in layers)
    for x in range(h):
        for y in range(h-x):
            assert sum(v*comb(i,x)*comb(j,y) for i,j,v in layers) == 0
    @cache
    def quotient(k):
        p = [0]*(U+k*V+1)
        for i,j,v in layers:
            p[i+k*j] += v
        for _ in range(h):
            for d in range(1,len(p)):
                p[d] += p[d-1]
            assert p.pop() == 0
        return p
    def at(k,d):
        p = quotient(k)
        return p[d] if d < len(p) else 0
    direct = []
    neg = []
    for k in range(2,U+1):
        p = quotient(k)
        nz = [d for d,v in enumerate(p) if v]
        direct.append((k,nz[0],nz[-1],min(p[nz[0]:nz[-1]+1])) if nz else (k,"zero"))
        if min(p) < 0:
            neg.append(("direct",k,next((d,v) for d,v in enumerate(p) if v < 0)))
    counts = [0,0]
    for j in range(V+1):
        for r in range(U+1):
            v = [at(k,j*k+r) for k in range(U+1,U+1+h)]
            for s in range(h):
                counts[0] += 1
                if v[0] < 0:
                    neg.append(("edge",j,r,s,v[0]))
                v = [y-x for x,y in zip(v,v[1:])]
        vals = {(x,y): at(U+2+x+y, j*(U+2+x+y)+U+1+x)
                for x in range(h) for y in range(h-x)}
        for x in range(h):
            for y in range(h-x):
                z = sum((-1)**(x+y-i-l)*comb(x,i)*comb(y,l)*vals[i,l]
                        for i in range(x+1) for l in range(y+1))
                counts[1] += 1
                if z < 0:
                    neg.append(("gap",j,x,y,z))
    print("order,bidegree,terms",h,(U,V),len(layers),
          "direct (k,lo,hi,min)",direct,"Newton counts",counts,
          "negative tests",len(neg),neg[:3],flush=True)
    return not neg

for tau,m in [((3,2),2),((4,3,2),3)]:
    print("attached",tau,m,flush=True)
    for label,(P,h) in zip(("residual after manifestly positive factors","full prefactor-free numerator"),
                           attached(tau,m)):
        print(label,flush=True)
        if certify(P,h):
            print("ALL k >= 2 certified",flush=True)
            break
```

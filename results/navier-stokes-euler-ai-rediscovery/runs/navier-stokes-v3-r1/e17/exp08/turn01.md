```python
import sympy as S
from itertools import permutations

z = S.Matrix([0, 0, 1])
def add(k, l): return tuple(a+b for a,b in zip(k,l))
def neg(k): return tuple(-a for a in k)
def length(k): return S.sqrt(sum(a*a for a in k))
def hel(k,s):
    return z + S.I*s*S.Matrix(k).cross(z)/length(k)
def leray(k,v):
    K = S.Matrix(k)
    return v - K*(K.dot(v)/K.dot(K)) if any(k) else v
def B(U,V):
    out = {}
    for k,u in U.items():
        for l,v in V.items():
            d = add(k,l)
            out[d] = out.get(d,S.zeros(3,1)) - S.I*u.dot(S.Matrix(l))*v
    return {d:y for d,x in out.items() if (y:=leray(d,x).applyfunc(S.simplify)) != S.zeros(3,1)}
def pair(U,V,weight):
    return S.simplify(sum(weight(k)*u.conjugate().dot(V[k]) for k,u in U.items() if k in V))

ks = [(3,0,0),(0,4,0),(-3,-4,0)]
ss = [1,1,-1]
v = {}
for k,s in zip(ks,ss):
    v[k] = hel(k,s)
    v[neg(k)] = v[k].conjugate()
n = B(v,v)
b = {k:u for k,u in n.items() if k not in v}
print("initial squared critical slope (Euler)",2*pair(v,n,length))
print("off-cutoff modes",sorted(b))
for i,j in [(0,1),(1,2),(2,0)]:
    k,l = ks[i],ks[j]
    d = add(k,neg(l))
    leak = {e:b[e] for e in [d,neg(d)]}
    bb = pair(leak,leak,lambda _:1)
    def feedback(weight):
        return S.simplify(pair(v,B(v,leak),weight)+pair(v,B(leak,v),weight))
    A,B0 = length(k),length(l)
    a,h = ss[i]*A,ss[j]*B0
    r2 = length(d)**2
    mean_c = 2*r2*(a+h)/((a+h)**2+r2)
    q = S.factor((A*(mean_c-h)+B0*(a-mean_c))/(a-h))
    assert feedback(lambda _:1) == -bb
    assert feedback(length) == -q*bb
    print(i,j,"leak L2 squared",bb,"mean signed frequency",mean_c,
          "effective critical weight",q,"critical curvature",2*feedback(length))
```

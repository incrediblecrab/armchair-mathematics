```python
from itertools import product
from functools import cache
import sympy as S

r, A, B, C, U, V, W = S.symbols("r A B C U V W")
L, R = (A, B, C), (U, V, W)
bits = (0, 1)
edges = ((A,V,1), (B,W,1), (C,U,1), (A,W,r))
D = S.prod(1-h*x*z for x,z,h in edges)
K = (r-A*U)/D

def move(left, u, v, e, m):
    x, z, dg = (e,v,e-u) if left else (u,e,v-e)
    return (m-x, z-m, dg), x, z

# One-axis operator as (monomial exponent, coefficient, project to zero).
# t and t0 are weights at positive and zero OLD coordinates.
def axis(left, d, t, t0):
    if left and d == -1:
        return [(1,t,False)]  # old source must be positive
    if (left and d == 1) or (not left and d == -1):
        if left:
            assert t0 == t  # no exceptional weight on this upward move
        return [(-1,t,False), (-1,-t,True)]  # (F-F(0))/x
    ans = [(d,t,False)]
    if t0 != t:
        ans.append((d,t0-t,True))
    return ans

@cache
def cleared_face(killed):
    # D times K with the specified marking variables set to zero.
    num = r if A in killed or U in killed else r-A*U
    return num*S.prod(1-h*x*z for x,z,h in edges
                      if x in killed or z in killed)

def cleared_kernel(left, u, v):
    # Common multiplier on both sides: (1+r)^2 * A B C U V W * D.
    marks, other = (L,R) if left else (R,L)
    ans = 0
    for e,m in product(bits, repeat=2):
        ds,x,z = move(left,u,v,e,m)
        weights = ((r,1+r if x else r), (1,1 if z else 1+r), (1,1))
        choices = [axis(left,d,t,t0) for d,(t,t0) in zip(ds,weights)]
        for term in product(*choices):
            killed = frozenset(X for X,(_,_,p) in zip(marks,term) if p)
            ans += cleared_face(killed)*S.prod(
                w*X**(1+d) for X,(d,w,_) in zip(marks,term))
    return S.prod(other)*ans

for u,v in product(bits, repeat=2):
    n = S.expand(cleared_kernel(True,u,v)-cleared_kernel(False,u,v))
    print("TS_L-S_RT, bits", (u,v), "cleared numerator:", n, flush=True)

init = K.subs(dict.fromkeys(L,0))
h = S.factor(1/((1-A)*(1-B)*(1-C)) + K.subs(dict.fromkeys(R,1)))
right_closure = S.factor(K.subs({U:0,V:0,W:1}))
print("T initial column:", init, "combined initial mass:", S.cancel((1+init)/(1+r)))
print("h:", h, "residual:", S.cancel(h-(1+r)/((1-r*A)*(1-B)*(1-C))))
print("c_R T when u=1:", right_closure,
      "residual:", S.cancel(right_closure-r/((1-r*A)*(1-B))))

# After division by r^a, the mass balance depends only on whether each
# coordinate is zero or positive. Thus these are all cases, not a cutoff.
for u,v in product(bits, repeat=2):
    residuals = set()
    for a,b,c in product(bits, repeat=3):
        mass = 0
        for e,m in product(bits, repeat=2):
            (da,db,dc),x,z = move(True,u,v,e,m)
            if min(a+da,b+db,c+dc) < 0:
                continue
            f = 1+r if x and a == 0 else r
            g = 1+r if not z and b == 0 else 1
            mass += f*g*r**da/(1+r)
        cL = int(v == 0 and a == b == 0)
        cRT = r*int(u == 1 and c == 0)
        residuals.add(S.cancel(1+r-mass-cL-cRT))
    print("h-hS_L-c_L-c_RT, bits", (u,v), "distinct residuals:", residuals)

for left,u,v in product((True,False), bits, bits):
    for e,m in product(bits, repeat=2):
        ds,x,z = move(left,u,v,e,m)
        assert sum(ds) == v-u  # active gap = sum of all three coordinates
        if (x,z) == (1,0):   # new closure, old first two coordinates zero
            assert ds[2] >= 0 and ds[2]-1 == v-u
    for g in bits:           # already closed: old gap = g-1
        survivors = []
        for e in bits:
            ds,x,z = move(left,u,v,e,0)
            if x == z and g+ds[2] >= 0:
                survivors.append(g+ds[2])
        new_gap = g-1+v-u
        assert survivors == ([new_gap+1] if new_gap >= -1 else [])
print("Gap accounting: active and new-closure increments exact on both sides;"
      " closed continuation unique above the barrier and absent at -2.")
```

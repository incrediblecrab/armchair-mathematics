```python
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np
import sympy as sp

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[:,i], A[i]) for i in range(4)]
D = I[:,::-1] @ np.diag([1,1,2,2])
W, seen = [I], {I.tobytes()}
for w in W:
    for s in S:
        v = w @ s
        if v.tobytes() not in seen:
            W.append(v)
            seen.add(v.tobytes())
assert len(W) == 1152

def rep(word):
    w = I
    for j in word:
        w = w @ S[int(j)-1]
    return w

t = sp.symbols("t")
for word,a,b in [("2",2-2*t,1), ("232",1,1+t)]:
    v = sp.Matrix([a,b,t*b,t*a])
    for w in (I,rep(word)):
        assert all(sp.rem(z,2*t**2-1,t)==0
                   for z in (t*sp.Matrix(w@D)-sp.eye(4))*v)
print("Both mixed torus types contain the full q-1 Hall subgroup of the split Levi torus.")

J = rep("121321324321") @ D
assert np.array_equal(J @ J, -2*I)
pairs = [(w[:,0], w[:,3]) for w in W]
def bound(a,b):
    h = gcd(0, *(int(2*v*v+z*z) for v,z in zip(a,b)))
    return h//(h & -h) if h else 0
def wedge(x,y):
    return np.array([x[i]*y[j]-x[j]*y[i] for i,j in combinations(range(4),2)])
def partial(p):
    x,y = p
    return bound(-2*x-J@y, 2*(J@x-y))
def overlap(p,s):
    x,y = p
    z,v = s
    return bound(2*wedge(x,z)-wedge(y,v), 2*(wedge(x,v)+wedge(y,z)))

full = [p for p in pairs if partial(p)==0]
dirs = []
for p in full:
    if all(overlap(p,s)!=0 for s in dirs):
        dirs.append(p)
assert all(sum(overlap(p,s)==0 for s in dirs)==1 for p in full)
assert len(dirs)==12
assert set(partial(p) for p in pairs)=={0,1,3,9}
assert set(overlap(p,s) for p,s in combinations(dirs,2))=={1,3}
print("Full cyclic directions:",len(dirs),"; proper intersections have order dividing 9.")

for M in (3,9):
    for T in range(M):
        if (2*T*T+1)%M:
            continue
        K = T*J-I
        def hits(ps):
            result = set()
            for x,y in ps:
                v = x+T*y
                for k in range(M):
                    if np.all((K@(k*v))%M==0):
                        result.add(tuple(k*v%M))
            return result
        total, by_full = hits(pairs), hits(dirs)
        assert total==by_full and len(total)==M*M
        print("torsion modulus, t residue, union already covered by full directions:",
              M,T,len(total))
        if M==3:
            K3 = T*rep("1232")@D-I
            assert any(np.all((K3@(x+T*y))%3==0) for x,y in pairs)

# Full directions overlap only in 3-torsion, cover 9 points there,
# and absorb every proper intersection (order 1, 3 or 9).
# Thus their union has size 9 + 12*((q+1)-3) = 12*q-15.
q = 2*t**2
am,ap = q+1-2*t,q+1+2*t
bm,bp = q**2+q+1-2*t*(q+1),q**2+q+1+2*t*(q+1)
rows = [
    ("",72,(q-1)**2,(q-1)**2), ("1",288,q**2-1,q**2-1),
    ("2",144,(q-1)*am,q-1), ("12",96,bm,1),
    ("232",144,(q-1)*ap,q-1), ("1232",192,q**2-q+1,3),
    ("121321",12,am**2,1), ("12132132",72,q**2+1,1),
    ("1213214321",96,bp,1), ("121321324321",24,(q+1)**2,12*q-15),
    ("121321324321324321",12,ap**2,1)]
x,u = sp.symbols("x u")
corrections = [
    (x+1)/(4*(x**2+1)), (x**2+x+1)/(6*(x**4-x**2+1)),
    1/(2*(x**2-x+1)), (x**2+4*x+1)/(48*(x**2+1)**2),
    1/(16*(x**2+1)), (4*x-5)/(16*(x+1)**2)]
delta = sp.Rational(11,16)-sum(corrections)
direct = sum(sp.Rational(c,1152)*(1-h/n) for _,c,n,h in rows)
assert sp.cancel(delta.subs(x,q)-direct)==0
for f in corrections:
    num,den = sp.fraction(sp.factor(-sp.diff(f,x)).subs(x,u+8))
    assert all(min(sp.Poly(p,u).all_coeffs())>=0 and p.subs(u,0)>0 for p in (num,den))
print("Verified delta is strictly increasing on x>=8; limit:", sp.limit(delta,x,sp.oo))
p = sp.factor(delta.subs(x,8))
group = 8**12*(8**6+1)*(8**4-1)*(8**3+1)*7
print("q=8: delta, |G|, derangements, gap above 89/325:",
      p,group,p*group,p-sp.Rational(89,325))
```

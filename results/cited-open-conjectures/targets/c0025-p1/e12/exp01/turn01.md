```python
from fractions import Fraction as F
from math import gcd, lcm, prod
import numpy as np
import sympy as s
from sympy.matrices.normalforms import smith_normal_form

# Columns are simple-root coordinates; roots 1 and 2 are long.
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]])
I = np.eye(4, dtype=int)
S = []
for i in range(4):
    a = I.copy()
    a[i] -= A[i]
    S.append(a)
D = np.fliplr(I) @ np.diag([2,2,1,1])
assert np.array_equal(D @ D, 2*I)
assert all(np.array_equal(D @ S[i], S[3-i] @ D) for i in range(4))

def key(a):
    return tuple(map(int, a.flat))

todo = [I]
W = {key(I): I}
while todo:
    a = todo.pop()
    for b in S:
        c = a @ b
        if key(c) not in W:
            W[key(c)] = c
            todo.append(c)
assert len(W) == 1152

coset = {key(w @ D) for w in W.values()}
x = s.symbols('x')
rows = []
while coset:
    k = min(coset)
    coset.remove(k)
    todo = [np.array(k).reshape(4,4)]
    B = s.Matrix(todo[0].tolist())
    size = 0
    while todo:
        a = todo.pop()
        size += 1
        for b in S:
            c = b @ a @ b
            t = key(c)
            if t in coset:
                coset.remove(t)
                todo.append(c)
    assert 1152 % size == 0
    det = s.factor((x*B-s.eye(4)).det())
    rows.append((B,1152//size,det))
rows.sort(key=lambda t: int(t[2].subs(x,2)))
assert len(rows) == 11 and sum(F(1,c) for _,c,_ in rows) == 1

def torus(B, a):
    M = smith_normal_form(a*B-s.eye(4), domain=s.ZZ)
    return tuple(abs(int(v)) for v in M.diagonal() if abs(v) > 1)

print("x=2^m, q=2*x^2; torus determinant | twisted centralizer | invariant factors at q=8")
for B,c,d in rows:
    print(d,c,torus(B,2),sep=" | ")

def ree_exp(a):
    return lcm(*(lcm(*torus(B,a)) for B,_,_ in rows))

for f in (3,5,7,9,15,21):
    q = 2**f
    a = 2**(f//2)
    r = 2*a
    t = [(torus(B,a),c) for B,c,_ in rows]
    def subtotal(e):
        return sum((1-F(prod(gcd(v,e) for v in ds),prod(ds)))/c for ds,c in t)
    E = {
        "Suzuki parabolic": lcm(q-1,q*q+1),
        "SL2 parabolic": q*q-1,
        "SU3.2": lcm(q*q-1,q*q-q+1),
        "Sz wr 2": lcm(q-1,q*q+1),
        "Sp4.2": lcm(q*q-1,q*q+1),
        "N[(q+1)^2]": 3*(q+1),
    }
    for sign in (-1,1):
        E[f"N[(q{sign:+}r+1)^2]"] = 3*(q+sign*r+1)
        E[f"N[Phi12,{sign:+}]"] = 3*(q*q+q+1+sign*r*(q+1))
    for p in s.factorint(f):
        E[f"subfield f0={f//p}"] = ree_exp(2**((f//p)//2))
    bounds = {h:subtotal(e) for h,e in E.items()}
    print("q =",q,"least subtotal:", min(bounds.items(),key=lambda z:z[1]),
          "inconclusive:", [h for h,L in bounds.items() if L <= F(89,325)])
    if f == 3:
        for h,L in bounds.items():
            print(" ",h,L)
```

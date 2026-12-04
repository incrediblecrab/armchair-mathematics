```python
from itertools import product, combinations_with_replacement
from collections import defaultdict

# F64 = F2[g]/(g^6+g+1), with w=g^21 and s=g^9.
P = [1]
for _ in range(63):
    z = P[-1] << 1
    P.append(z ^ (0b1000011 if z & 64 else 0))
assert P[-1] == 1 and len(set(P[:-1])) == 63
L = {v:i for i,v in enumerate(P[:-1])}
def mul(a,b):
    return P[(L[a]+L[b])%63] if a and b else 0
def power(a,n):
    return P[L[a]*n%63]
def rank(rows):
    B = {}
    for r in rows:
        r = list(r)
        for j in sorted(B):
            if r[j]:
                c = r[j]
                r = [a ^ mul(c,b) for a,b in zip(r,B[j])]
        j = next((i for i,a in enumerate(r) if a), None)
        if j is not None:
            c = power(r[j],-1)
            B[j] = [mul(c,a) for a in r]
    return len(B)

w = P[21]
D = list(product(range(3),repeat=4))
X = (0,9,18,32,41)
Z = [(1,)+tuple(P[(21*c+9*k*i)%63] for i,c in enumerate(D[n],1))
     for n in X for k in range(7)]
assert len(set(Z)) == 35

# Explicit curve: [1:t^2:y:t^(-1):t],
# y^3 = w*t^5+(w+1)*t^(-2), t != 0.
def on_curve(z):
    _,a,y,b,t = z
    return (a == power(t,2) and b == power(t,-1) and
            power(y,3) == (mul(w,power(t,5)) ^ mul(w^1,power(t,-2))))
print("exceptional centers:", X, "distinct points on explicit curve:", sum(map(on_curve,Z)))
assert all(map(on_curve,Z))

for d in (3,4):
    U = [tuple(s.count(i) for i in range(5))
         for s in combinations_with_replacement(range(5),d)]
    evalrank = rank([[P[sum(L[a]*i for a,i in zip(z,u))%63] for u in U] for z in Z])
    # Reduce each restricted monomial into the free Laurent basis t^e*y^q,
    # 0 <= q < 3, using the monic cubic relation in y.
    forms = []
    for _,a,q,b,c in U:
        e = 2*a-b+c
        forms.append({(e,q):1} if q<3 else {(e+5,q-3):w,(e-2,q-3):w^1})
    keys = sorted(set().union(*forms))
    cr = rank([[f.get(k,0) for k in keys] for f in forms])
    assert evalrank == cr
    print("degree",d,"point rank",evalrank,"curve restriction rank",cr,
          "common kernel dimension",len(U)-cr,
          "Laurent basis sizes by y degree",[sum(q==j for e,q in keys) for j in range(3)])
```

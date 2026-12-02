```python
from collections import Counter
from functools import cache
from math import gcd, lcm, prod
import sympy as sp

@cache
def merge(a, b):
    return tuple(sorted(a + b))

def mul(a, b):
    out = Counter()
    for u, x in a.items():
        for v, y in b.items():
            out[merge(u, v)] += x*y
    return {u:x for u, x in out.items() if x}

# A type is a tuple of child type IDs, canonically sorted.
types, sizes, F, columns = [], [], [], []
def forests(left, start=0):
    if left == 0:
        yield ()
        return
    for j in range(start, len(types)):
        if sizes[j] > left:
            break
        for tail in forests(left-sizes[j], j):
            yield (j,) + tail

def log_derivative(f):
    layers = [{u:x for u,x in f.items() if sum(u) == k} for k in range(8)]
    d = [{}]
    for k in range(1,8):
        v = Counter({u:k*x for u,x in layers[k].items()})
        for i in range(1,k):
            v.subtract(mul(d[i], layers[k-i]))
        d.append({u:x for u,x in v.items() if x})
    return {u:x for row in d for u,x in row.items()}

for s in range(1,9):
    for children in list(forests(s-1)):
        f = {():1}
        for j in children:
            f = mul(f, F[j])
        # f accounts for every nonempty connected W containing the root.
        # Group edge inclusion-exclusion for X_U by the root component W.
        if s < 8:
            x = Counter()
            for u, a in f.items():
                w = s-sum(u)
                x[merge(u,(w,))] += (-1)**(w-1)*a
            f.update({u:a for u,a in x.items() if a})  # W empty in F_U
        else:
            columns.append({():1, **log_derivative(f)})
        types.append(children)
        sizes.append(s)
        F.append(f)

@cache
def code(j):
    return '(' + ''.join(code(i) for i in types[j]) + ')'

ids = [i for i,s in enumerate(sizes) if s == 8]
assert len(ids) == len(columns) == 115
def partitions(k, lo=1):
    if not k:
        yield ()
    for i in range(lo,k+1):
        for v in partitions(k-i,i):
            yield (i,) + v

rows = [u for k in range(8) for u in partitions(k)]
A = sp.Matrix([[col.get(u,0) for col in columns] for u in rows])
K = {(1,1,1,1,3):3, (2,2,3):1, (1,1,1,2,2):-4}
b = sp.Matrix([7*K.get(u,0) for u in rows])  # t*d/dt multiplies layer 7 by 7
dual = A.T.nullspace()
print("rooted counts:", [sizes.count(k) for k in range(1,9)])
print("matrix:", A.shape, "rank:", len(rows)-len(dual), flush=True)
obs = [v for v in dual if v.dot(b)]
if obs:
    v = min(obs, key=lambda x: sum(a != 0 for a in x))
    v *= lcm(*(int(a.q) for a in v))
    v /= gcd(*(int(a) for a in v))
    assert v.T*A == sp.zeros(1,115)
    print("INFEASIBLE even over Q, all m. Left certificate (partition, multiplier):",
          [(u,int(a)) for u,a in zip(rows,v) if a])
    print("certificate on target:", v.dot(b))
else:
    import numpy as np
    from scipy.optimize import linprog, milp, Bounds, LinearConstraint
    print("target is in the rational span", flush=True)
    # Row reduction preserves all equations, including equal inventory size.
    R = A.row_join(-b).rref()[0]
    R = R[:A.rows-len(dual),:]
    ri = []
    for row in R.tolist():
        scale = lcm(*(int(a.q) for a in row))
        vals = [int(a*scale) for a in row]
        g = gcd(*vals)
        ri.append([v//g for v in vals])
    Rn = np.array(ri, dtype=float)
    H, target = Rn[:,:-1], -Rn[:,-1]
    h = len(ids)
    P = np.column_stack((H,-H))
    obj = np.r_[np.ones(h),np.zeros(h)]
    lp = linprog(obj,A_eq=P,b_eq=target,bounds=(0,None),method="highs")
    print("LP m per unit c:", lp.fun, flush=True)
    if lp.success:
        from fractions import Fraction
        y = sp.Matrix([sp.Rational(str(Fraction(float(x)).limit_denominator(10**6)))
                       for x in lp.eqlin.marginals])
        E = sp.Matrix(ri)
        val = y.dot(-E[:,-1])
        yy = list(y.T*E[:,:-1])
        if all(0 <= z <= 1 for z in yy):
            print("certified rational lower bound m >= c *", val, flush=True)
    M = np.column_stack((P,-target))
    C = np.vstack((M,np.r_[obj,0]))
    r = milp(np.r_[obj,0], integrality=np.ones(2*h+1),
             bounds=Bounds(np.r_[np.zeros(2*h),1],np.r_[np.full(2*h,12),np.inf]),
             constraints=LinearConstraint(C,np.r_[np.zeros(len(M)),-np.inf],
                                           np.r_[np.zeros(len(M)),12]),
             options={"time_limit":100})
    print("MILP status:",r.message,flush=True)
    if r.x is not None:
        z = list(map(int,np.rint(r.x)))
        d = sp.Matrix([z[i]-z[h+i] for i in range(h)])
        c = z[-1]
        assert c >= 1 and A*d == c*b and sum(d) == 0
        sides = [[ids[i] for i,x in enumerate(d) for _ in range(max(0,int(sign*x)))]
                 for sign in (1,-1)]
        assert len(sides[0]) <= 12
        while len(sides[0]) < 3:
            for side in sides:
                side.append(ids[0])
        n = 1+8*len(sides[0])
        print("verified c, m, n:", c,len(sides[0]),n)
        print("inventories (rooted parentheses):",
              [dict(Counter(code(j) for j in side)) for side in sides])
        mod = 998244353
        for q in (3,243):
            p = [0]+[pow((1-pow(q,i,mod))%mod,-1,mod) for i in range(1,n+1)]
            @cache
            def B(children):
                arr = [0,1]
                for j in children:
                    a = B(types[j])
                    s = sum(v*p[i] for i,v in enumerate(a))%mod
                    f = [s]+[-v for v in a[1:]]
                    new = [0]*(len(arr)+len(f)-1)
                    for i,x in enumerate(arr):
                        for k,y in enumerate(f):
                            new[i+k] += x*y
                    arr = [v%mod for v in new]
                return tuple(arr)
            den = prod((1-pow(q,i,mod))%mod for i in range(1,n+1))%mod
            print("full N_T at",q,"mod",mod,
                  [den*sum(a*p[i] for i,a in enumerate(B(tuple(side))))%mod for side in sides])
```

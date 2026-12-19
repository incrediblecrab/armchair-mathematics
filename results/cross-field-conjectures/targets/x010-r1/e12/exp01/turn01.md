```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, sqrt
from collections import Counter
from random import Random
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = monotonic()
pairs = list(combinations(range(4), 2))
triangle_edges = [(0, 1), (0, 2), (1, 2)]

def cross(x, y):
    return x[0]*y[1] - x[1]*y[0]

def balance(X, p, J, r):
    assert sum(p) == 1 and min(p) > 0 and min(J.values()) >= 0
    for i, x in enumerate(X):
        for k, rate in enumerate((1, r)):
            force = sum(w*(x[k]-X[b if a == i else a][k])
                        for (a, b), w in J.items() if i in (a, b))
            assert force == p[i]*rate*x[k]

def cycle_faces(P, g):
    T = tuple(tuple(map(F, x)) for x in P)
    dets = [cross(T[1], T[2]), cross(T[2], T[0]), cross(T[0], T[1])]
    if not sum(dets):
        return
    o = [z/sum(dets) for z in dets]
    if min(o) <= 0:
        return
    lam = [F(z, sum(g)) for z in g]
    y = tuple(sum(lam[i]*T[i][k] for i in range(3)) for k in range(2))
    if y[1] >= 0:
        return
    uv = [u*v for u, v in T]
    den = sum(a*b for a, b in zip(lam, uv)) - y[0]*y[1]
    if not den:
        return
    p3 = sum(a*b for a, b in zip(o, uv))/den
    p = [o[i]-p3*lam[i] for i in range(3)] + [p3]
    if min(p) <= 0:
        return
    X = T + (y,)
    A, B = [sum(w*x[k]**2 for w, x in zip(p, X)) for k in range(2)]
    U = {(i,j): X[i][0]*X[j][0]/A for i,j in pairs}
    V = {(i,j): X[i][1]*X[j][1] for i,j in pairs}
    a, b = U[0,1], U[2,3]
    c, d = V[0,1], V[2,3]
    det = (1+a)*d-(1+b)*c
    if not det:
        return
    q, t = (a*d-b*c)/det, (b-a)/det
    r = q-t*B
    if r <= 1:
        return
    J = {(i,j): p[i]*p[j]*(q+(q-1)*U[i,j]+t*V[i,j]) for i,j in pairs}
    assert J.pop((0,1)) == J.pop((2,3)) == 0
    if min(J.values()) <= 0:
        return
    balance(X, p, J, r)
    counts["positive cycles"] += 1
    cuts = []
    for i, j in triangle_edges:
        u, v = T[i]
        du, dv = T[j][0]-u, T[j][1]-v
        if du and 0 <= (y[0]-u)/du <= 1:
            m = dv/du
            cuts.append((v+m*(y[0]-u), m, v-m*u, (i,j)))
    lo, hi = min(z[0] for z in cuts), max(z[0] for z in cuts)
    assert lo < y[1] < hi
    theta = (y[1]-lo)/(hi-lo)
    q3 = sum(w for e,w in J.items() if 3 in e)/p3
    assert q3 <= r
    XX = T + ((y[0],hi), (y[0],lo))
    pp = p[:3] + [p3*theta, p3*(1-theta)]
    JJ = {}
    for (i,j), w in J.items():
        if j == 3:
            JJ[i,3], JJ[i,4] = theta*w, (1-theta)*w
        else:
            JJ[i,j] = w
    JJ[3,4] = p3*theta*(1-theta)*(r-q3)
    balance(XX, pp, JJ, r)  # coincident copies, if any, can be merged
    Bs = B + p3*(hi-y[1])*(y[1]-lo)
    assert sum(w*x[1]**2 for w,x in zip(pp,XX)) == Bs
    for l,h in product(cuts, repeat=2):
        if l[0] == lo and h[0] == hi and l[1]*h[1] > 0:
            assert l[1]*h[1]*A + Bs == -l[2]*h[2]
            yield (P, g, l[3], h[3], r, A, Bs)

# Exact arithmetic in Q(sqrt(D),sqrt(E)). On each chosen side, the two
# incident hubs give only the vertex and tangency roots. Thus only its
# opposite hub can introduce a radical.
Z, O = (0,0,0,0,1), (1,0,0,0,1)
def mk(a,b,c,d,s):
    assert s
    if not (a or b or c or d):
        return Z
    g = gcd(a,b,c,d,s)*(1 if s > 0 else -1)
    return a//g,b//g,c//g,d//g,s//g
def R(x):
    return (x.numerator,0,0,0,x.denominator)
def neg(x):
    a,b,c,d,s = x
    return (-a,-b,-c,-d,s)
def add(x,y):
    if x == Z: return y
    if y == Z: return x
    a,b,c,d,s = x
    h,i,j,k,t = y
    return mk(a*t+s*h,b*t+s*i,c*t+s*j,d*t+s*k,s*t)
def sub(x,y):
    return add(x,neg(y))
def mul(x,y):
    if x == Z or y == Z: return Z
    if x == O: return y
    if y == O: return x
    a,b,c,d,s = x
    h,i,j,k,t = y
    return mk(a*h+D*b*i+E*c*j+D*E*d*k,
              a*i+b*h+E*(c*k+d*j),
              a*j+c*h+D*(b*k+d*i),
              a*k+d*h+b*j+c*i,s*t)
def inv(x):
    a,b,c,d,s = x
    if c or d: conjugate = (a,b,-c,-d,s)
    elif b: conjugate = (a,-b,0,0,s)
    else: return mk(s,0,0,0,a)
    return mul(conjugate,inv(mul(x,conjugate)))
def sg(x):
    return (x > 0)-(x < 0)
def sg2(a,b,f):
    if a*b >= 0: return sg(a) or sg(b)
    return sg(a)*sg(a*a-f*b*b)
def sign(x):
    a,b,c,d,s = x
    p,q = sg2(a,b,D),sg2(c,d,D)
    if p*q >= 0: return p or q
    return p*sg2(a*a+D*b*b-E*(c*c+D*d*d),2*(a*b-E*c*d),D)
def approx(x):
    a,b,c,d,s = x
    return a/s+(b/s)*sqrt(D)+(c/s)*sqrt(E)+(d/s)*sqrt(D*E)
def show(x):
    a,b,c,d,s = x
    return str((sp.Integer(a)+b*sp.sqrt(D)+c*sp.sqrt(E)+d*sp.sqrt(D*E))/s)
def dot(x,y):
    t = Z
    for a,b in zip(x,y):
        if a != Z and b != Z: t = add(t,mul(a,b))
    return t

def face_sites(P, sides, r):
    global D,E
    pending = []
    for i,j in sides:
        u,v = map(F,P[i])
        du,dv = P[j][0]-u,P[j][1]-v
        roots = [(F(0),0,1),(F(1),0,1)]
        for const,slope in [(u,du),(v,dv),(du*r*v-dv*u,du*dv*(r-1))]:
            if slope:
                roots.append((-const/slope,0,1))
        for hu,hv in P:
            a = (r-1)*du*dv
            b = (r-1)*(du*v+u*dv)-r*hu*dv+hv*du
            c = (r-1)*u*v-r*hu*v+hv*u
            if not a:
                if b: roots.append((-c/b,0,1))
                continue
            disc = b*b-4*a*c
            if disc < 0: continue
            rad = disc.numerator*disc.denominator
            for s in (-1,1):
                t0,t1 = -b/(2*a), F(s,disc.denominator)/(2*a)
                z = isqrt(rad)
                if z*z == rad: roots.append((t0+t1*z,0,1))
                else: roots.append((t0,t1,rad))
        for a,b,f in roots:
            if sg2(a,b,f) >= 0 and sg2(a-1,b,f) <= 0:
                pending.append((u,v,du,dv,a,b,f))
    base = []
    for f in sorted({t[-1] for t in pending}):
        if any(isqrt(f*k)**2 == f*k for k in [1]+base): continue
        base.append(f)
    assert len(base) <= 2
    D,E = (base+[1,1])[:2]
    sites = set()
    for u,v,du,dv,a,b,f in pending:
        t = R(a)
        if b:
            for s,k in enumerate((1,D,E,D*E)):
                z = isqrt(f*k)
                if z*z == f*k:
                    w = b*F(z,k)
                    coeff = [0]*4
                    coeff[s] = w.numerator
                    t = add(t,mk(*coeff,w.denominator))
                    break
            else: raise AssertionError("unrepresented radical")
        sites.add((add(R(u),mul(R(du),t)),add(R(v),mul(R(dv),t))))
    return sorted(sites)

def solve(M,b):
    n = len(b)
    H = [list(row)+[v] for row,v in zip(M,b)]
    for j in range(n):
        i = next((i for i in range(j,n) if H[i][j] != Z),None)
        if i is None: raise ArithmeticError("singular nominated basis")
        H[i],H[j] = H[j],H[i]
        f = inv(H[j][j])
        nz = [k for k in range(j+1,n+1) if H[j][k] != Z]
        for k in nz: H[j][k] = mul(H[j][k],f)
        for i in range(j+1,n):
            a = H[i][j]
            if a != Z:
                for k in nz: H[i][k] = sub(H[i][k],mul(a,H[j][k]))
    out = [Z]*n
    for j in reversed(range(n)):
        out[j] = sub(H[j][-1],dot(H[j][j+1:n],out[j+1:]))
    return out

def interval(X,r):
    n = len(X)
    m = 2*n+1
    b = [O]+[Z]*(m-1)
    cols, obj = [], []
    for i,(u,v) in enumerate(X):
        a = [Z]*m
        a[0],a[2*i+1],a[2*i+2] = O,neg(u),neg(mul(R(r),v))
        cols.append(a)
        obj.append(mul(u,u))
    for i,j in combinations(range(n),2):
        a = [Z]*m
        for k in (0,1):
            d = sub(X[i][k],X[j][k])
            a[1+2*i+k],a[1+2*j+k] = d,neg(d)
        cols.append(a)
        obj.append(Z)
    N = len(cols)
    eye = [[O if j == i else Z for j in range(m)] for i in range(m)]
    allcols = cols+eye
    M = np.array([[approx(z) for z in a] for a in cols]).T
    aug = np.column_stack((M,np.eye(m)))
    rhs = np.eye(m)[0]
    fs = np.array([approx(z) for z in obj])
    result = []
    for direction in (1,-1):
        lp = linprog(direction*fs,A_eq=M,b_eq=rhs,bounds=(0,None),
                     method="highs-ds",options={"presolve":False})
        if not lp.success: raise ArithmeticError("basis search: "+lp.message)
        y = lp.eqlin.marginals
        costs = obj[:] if direction == 1 else [neg(t) for t in obj]
        costs += [R(F(float(v)).limit_denominator(10**8)) for v in y]
        rc = abs(direction*fs-M.T@y)/(1+abs(direction*fs)+abs(M).T@abs(y))
        pos = sorted(np.flatnonzero(lp.x > 1e-10),key=lambda j:-lp.x[j])
        tight = sorted(np.flatnonzero(rc < 1e-9),key=lambda j:rc[j])
        pins = sorted(range(N,N+m),key=lambda j:abs(y[j-N]))
        Q,idx = [],[]
        for j in dict.fromkeys(pos+tight+pins):
            v = aug[:,j].copy()
            v /= np.linalg.norm(v)
            for _ in range(2):
                for w in Q: v -= np.dot(w,v)*w
            norm = np.linalg.norm(v)
            if norm < 1e-10: continue
            Q.append(v/norm)
            idx.append(j)
            if len(idx) == m: break
        if len(idx) != m: raise ArithmeticError("incomplete basis")
        BT = [allcols[j] for j in idx]
        basis = list(zip(*BT))
        xb = solve(basis,b)
        cb = [costs[j] for j in idx]
        yb = solve(BT,cb)
        if not all(dot(a,xb) == h for a,h in zip(basis,b)):
            raise ArithmeticError("primal residual")
        if not all(sign(x) >= 0 and (j<N or x == Z) for j,x in zip(idx,xb)):
            raise ArithmeticError("primal sign")
        if not all(sign(sub(c,dot(a,yb))) >= 0 for c,a in zip(costs,cols)):
            raise ArithmeticError("dual sign")
        if dot(cb,xb) != yb[0]: raise ArithmeticError("duality gap")
        result.append(yb[0] if direction == 1 else neg(yb[0]))
    return result

counts = Counter()
control = (((1,1),(-2,2),(1,-3)),(1,3,3))
controls = list(cycle_faces(*control))
assert len(controls) == 1 and controls[0][-3:] == (F(3,2),F(1,2),F(3,2))
r = F(3,2)
Y = [(1,1),(-2,2),(0,F(-4,3)),(F(-3,5),F(-1,3))]
py = [F(i,21) for i in (7,2,7,5)]
jy = {e:F(j,504) for e,j in zip(pairs,(4,84,45,42,0,0))}
balance(Y,py,jy,r)
axis = [(0,F(4,3)),(0,F(-4,3))]
balance(axis,[F(1,2)]*2,{(0,1):F(3,8)},r)
mom = tuple(sum(w*x[k]**2 for w,x in zip(py,Y)) for k in (0,1))
assert mom == (F(4,5),F(4,3))
assert (F(5,8)*mom[0], F(5,8)*mom[1]+F(3,8)*F(16,9)) == controls[0][-2:]
CX = face_sites(control[0],controls[0][2:4],r)
assert all((R(u),R(v)) in CX for u,v in Y+axis)
print("control: split and 5/8 mixture verified; full face",
      [show(z) for z in interval(CX,r)], "sites",len(CX),flush=True)

# The log provides no list of the other 617 inputs. Regenerate an explicit
# grid, retaining every nonsingular positive omitted-01,23 cycle found.
counts.clear()
grid = []
for a,b,c,d in product((1,2,3),(1,2,4),(-3,-1,0,1,2),(2,3,5)):
    P = ((1,1),(-a,b),(c,-d))
    for g in product(range(1,5),repeat=3):
        if gcd(*g) == 1:
            grid.extend(cycle_faces(P,g))
Random(1729).shuffle(grid)
print("grid:", dict(counts), "positive-slope-product faces:",len(grid),flush=True)
stats = Counter()
errors = Counter()
examples = set()
for num,(P,g,el,eh,r,A,Bs) in enumerate(grid):
    if monotonic()-start > 225: break
    X = face_sites(P,(el,eh),r)
    try:
        l,h = interval(X,r)
    except ArithmeticError as err:
        errors[str(err)] += 1
        if sum(errors.values()) <= 3: print("UNRESOLVED",P,g,el,eh,r,str(err),flush=True)
        continue
    dl,dh = sign(sub(R(A),l)),sign(sub(h,R(A)))
    key = "outside" if min(dl,dh)<0 else "endpoint" if min(dl,dh)==0 else "strictly inside"
    stats[key] += 1
    tag = (sign(l)>0,any(h[1:4]),key)
    if tag not in examples or key == "outside":
        examples.add(tag)
        print("EXACT",key,"P",P,"bary weights",g,"lower/upper edges",el,eh,
              "rho",r,"split",str(A),str(Bs),"interval",show(l),show(h),
              "face sites",len(X),flush=True)
    if key == "outside": break
print("certified:",dict(stats),"unresolved:",dict(errors),
      "untested:",len(grid)-sum(stats.values())-sum(errors.values()),
      "elapsed seconds:",round(monotonic()-start,1))
```

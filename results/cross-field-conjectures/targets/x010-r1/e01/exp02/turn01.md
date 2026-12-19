```python
from itertools import product, combinations
from functools import lru_cache
import sympy as S
import numpy as np
from scipy.optimize import linprog

Q = S.Rational
r = Q(32, 7)
t = S.symbols("t", real=True)

@lru_cache(None)
def side_points(V, W, H):
    s = V[0] + t*(W[0]-V[0])
    z = V[1] + t*(W[1]-V[1])
    u, v = 3*s-4*z, 4*s+3*z  # five times the physical coordinates
    du, dv = u.diff(t), v.diff(t)
    polys = [u, v, dv*u-du*r*v]
    for h, k in H:
        U, Vv = 3*h-4*k, 4*h+3*k
        polys.append(r*(u-U)*v-u*(v-Vv))
    roots = {S.S.Zero, S.S.One}
    for expr in polys:
        p = S.Poly(expr, t)
        if p.degree() > 0:
            for w in S.polys.polytools.real_roots(p, radicals=True):
                if 0 <= w <= 1:
                    roots.add(w)
    return {(S.expand(s.subs(t,w)), S.expand(z.subs(t,w))) for w in roots}

def dictionary(a,b,c,d):
    V = ((1,-1-a),(1,1+b),(-1,1+d),(-1,-1-c))
    D = set().union(*(side_points(V[i],V[(i+1)%4],V) for i in range(4)))
    C = sorted(((s,z) for s,z in D if abs(s)==1),
               key=lambda x:(int(x[0]),float(x[1])))
    return len(D), C

def moment_witness(a,b,c,d,C):
    law = {}
    for s,L,R in [(1,1+a,1+b),(-1,1+d,1+c)]:
        lo = Q(3,4)
        w = (1-L*lo)/(L*(R-lo))
        assert 0 <= w <= 1
        for y,f in [(lo,1-w),(R,w)]:
            for tau,mass in [(-L,f*y/(L+y)),(y,f*L/(L+y))]:
                x = (s,s*tau)
                assert x in C
                law[x] = law.get(x,0)+mass/2
    assert [sum(p*f(s,z) for (s,z),p in law.items()) for f in
            [lambda s,z:1,lambda s,z:s,lambda s,z:z,
             lambda s,z:s*z,lambda s,z:z*z]] == [1,0,0,0,1]

def system(C):
    n = len(C)
    edges = list(combinations(range(n),2))
    M = S.zeros(5+2*n,n+len(edges))
    B = S.zeros(M.rows,1)
    B[0] = B[4] = 1
    for i,(s,z) in enumerate(C):
        for k,f in enumerate((1,s,z,s*z,z*z)):
            M[k,i] = f
        M[5+2*i,i], M[6+2*i,i] = -(23*s+12*z), -(12*s+16*z)
    for k,(i,j) in enumerate(edges,n):
        for h in range(2):
            f = C[i][h]-C[j][h]
            M[5+2*i+h,k], M[5+2*j+h,k] = f,-f
    # The edge variables are 7*J.
    return M,B,edges

def numeric(M,B):
    A = np.array(M.evalf(),dtype=float)
    b = np.array(B,dtype=float).ravel()
    res = linprog(np.ones(M.cols),A_eq=A,b_eq=b,bounds=(0,None),method="highs")
    return res,A,b

def exact_rational_primal(M,B,res):
    idx = np.flatnonzero(res.x>1e-9).tolist()
    H = M[:,idx]
    x,free = H.gauss_jordan_solve(B)
    if free.rows:
        x = x.subs({v:0 for v in free})
    assert H*x == B and all(v>=0 for v in x)
    return dict(zip(idx,x))

def separator(M,B,A,b):
    # Force strictly positive margins before rationalizing the dual.
    U = np.vstack((-A.T,b))
    h = -np.ones(U.shape[0])
    k = M.rows
    lp = linprog(np.r_[np.zeros(k),1.],
                 A_ub=np.vstack((np.c_[U,np.zeros(len(h))],
                                 np.c_[np.eye(k),-np.ones(k)],
                                 np.c_[-np.eye(k),-np.ones(k)])),
                 b_ub=np.r_[h,np.zeros(2*k)],
                 bounds=[(None,None)]*k+[(0,None)],method="highs")
    assert lp.success,lp.message
    for den in (1,10,100,1000,10000,1000000):
        y = S.Matrix([Q(round(v*den),den) for v in lp.x[:k]])
        if (B.T*y)[0] >= 0:
            continue
        margins = M.T*y
        if all(S.expand(v).is_nonnegative is True for v in margins):
            return list(y), (B.T*y)[0]
    return None

first_bad = True
first_good = True
for a,b,c,d in product((Q(0),Q(1,4)),(Q(0),Q(1)),(Q(0),Q(1)),(Q(0),Q(1,4))):
    pars = (a,b,c,d)
    size,C = dictionary(*pars)
    moment_witness(*pars,C)
    R = [x for x in C if all(v.is_Rational for v in x)]
    M,B,E = system(R)
    res,_,_ = numeric(M,B)
    if res.success:
        sol = exact_rational_primal(M,B,res)
        print(pars, "|S|,contacts,rational:",size,len(C),len(R),
              "EXACT dictionary design; masses:",sum(i<len(R) for i in sol),flush=True)
        if first_good and any(pars):
            print("  sites/masses:",[(R[i],p) for i,p in sol.items() if i<len(R)])
            print("  edges/J:",[(tuple(R[j] for j in E[i-len(R)]),p/7)
                                for i,p in sol.items() if i>=len(R)],flush=True)
            first_good=False
        continue
    M,B,E = system(C)
    res,A,h = numeric(M,B)
    print(pars,"|S|,contacts,rational:",size,len(C),len(R),
          "full contact LP:",res.message,flush=True)
    if res.status == 2 and first_bad:
        cert = separator(M,B,A,h)
        print("  contacts (s,z):",C)
        print("  exact separator (5 moments, then 2 multipliers/site), RHS:",cert,flush=True)
        if cert is not None:
            first_bad=False
    elif res.success:
        print("  active sites:",[C[i] for i in range(len(C)) if res.x[i]>1e-9])
        print("  active edges:",[(C[i],C[j]) for k,(i,j) in enumerate(E,len(C))
                                 if res.x[k]>1e-9],flush=True)
```

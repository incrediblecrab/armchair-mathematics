```python
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod
from collections import defaultdict, Counter
import sympy as s
import numpy as np
from scipy.optimize import linprog

R = s.Rational
Z = (0, 0, 0, 0)

@cache
def parts(d):
    return sorted((v[::-1] for v in combinations_with_replacement(range(d+1), 4)
                   if sum(v) == d), reverse=True)

def dominates(u, v):
    return all(sum(u[:i]) >= sum(v[:i]) for i in range(1, 4))

def name(v):
    return ''.join(str(a) for a in v if a)

def cols(v):
    return tuple(sum(a >= j for a in v) for j in range(1, v[0]+1))

# Coefficients of an elementary product in m (strip=False) or s (Pieri).
@cache
def ec(q, v, strip):
    if not q:
        return int(v == Z)
    total = 0
    for I in combinations(range(4), q[0]):
        w = tuple(v[i] - (i in I) for i in range(4))
        u = tuple(sorted(w, reverse=True))
        if u[-1] >= 0 and (not strip or w == u):
            total += ec(q[1:], u, strip)
    return total

@cache
def bases(d):
    V = parts(d)
    keys = [cols(v) for v in V]
    dims = [prod(R(v[i]-v[j]+j-i, j-i) for i,j in combinations(range(4),2))
            for v in V]
    M = s.Matrix([[ec(q,v,False) for q in keys] for v in V])
    S = s.diag(*dims) * s.Matrix([[ec(q,v,True) for q in keys] for v in V])
    return keys, M, S, S*M.inv()

def sparse(v, keys):
    return {k:x for k,x in zip(keys,v) if x}

def mul(a,b):
    c = defaultdict(int)
    for u,x in a.items():
        for v,y in b.items():
            c[tuple(sorted(u+v,reverse=True))] += x*y
    return {k:x for k,x in c.items() if x}

def atoms(d):
    V = parts(d)
    keys, _, S, _ = bases(d)
    T = S.inv()
    for i,u in enumerate(V):
        yield d, "S"+name(u), sparse(T[:,i], keys)
        for j,v in enumerate(V):
            if u == v or not dominates(u,v):
                continue
            if any(w not in (u,v) and dominates(u,w) and dominates(w,v) for w in V):
                continue
            yield d, "D"+name(u)+":"+name(v), sparse(T[:,i]-T[:,j], keys)

# Off-diagonal entries of the Jack operator scaled to alpha=t=1/tau.
@cache
def unsqueeze(v):
    out = Counter()
    for i,j in combinations(range(4),2):
        for k in range(1,v[j]+1):
            w = list(v)
            w[i] += k
            w[j] -= k
            out[tuple(sorted(w,reverse=True))] += v[i]-v[j]+2*k
    return out

def a(v):
    return sum((3-i)*x for i,x in enumerate(v))

def b(v):
    return sum(x*(x-1)//2 for x in v)

def jet(u,t):
    V = parts(sum(u))
    c, cp = {u:s.S.One}, {u:s.S.Zero}
    for v in V:
        if v == u or not dominates(u,v):
            continue
        B = b(u)-b(v)
        den = a(u)-a(v)+t*B
        H = unsqueeze(v)
        c[v] = sum(z*c.get(w,0) for w,z in H.items())/den
        cp[v] = (sum(z*cp.get(w,0) for w,z in H.items())-B*c[v])/den
    C = s.Matrix([c.get(v,0) for v in V])
    Cp = s.Matrix([cp.get(v,0) for v in V])
    orbit = s.Matrix([24//prod(int(s.factorial(k)) for k in Counter(v).values()) for v in V])
    N, Np = orbit.dot(C), orbit.dot(Cp)
    return C/N, (Cp*N-C*Np)/N**2

def run(r):
    d = 3*r
    U, V = (r+1,r,r-1,0), (r,r,r,0)
    P = parts(d)
    keys, M, S, mon_to_S = bases(d)
    def F(t):
        A, Ap = jet(U,R(t))
        B, Bp = jet(V,R(t))
        return mon_to_S*(A-B), mon_to_S*(Ap-Bp)
    f0, f1 = F(0)
    unit = s.eye(len(P))
    assert F(1)[0] == unit[:,P.index(U)]-unit[:,P.index(V)]
    expected = s.zeros(len(P),1)
    for u,sign in [(U,1),(V,-1)]:
        expected[P.index(u)] = sign/prod(s.binomial(4,j) for j in cols(u))
    assert f0 == S*expected and sum(f1) == 0
    print("\nr =",r,"coordinates in normalized Schurs", flush=True)
    print("F0", sparse(f0, list(map(name,P))))
    print("F1", sparse(f1, list(map(name,P))))

    gens = [g for j in range(1,d+1) for g in atoms(j)]
    labels, rays = [], []
    def visit(rem,start,poly,lbl):
        if not rem:
            labels.append(lbl)
            rays.append(S*s.Matrix([poly.get(q,0) for q in keys]))
            return
        for i in range(start,len(gens)):
            j,n,g = gens[i]
            if j > rem:
                break
            visit(rem-j,i,mul(poly,g),lbl+(n,))
    visit(d,0,{():1},())
    print("product count by number of factors",sorted(Counter(map(len,labels)).items()),flush=True)
    G = s.Matrix.hstack(*rays)
    A = np.array(G,dtype=float)
    eq = np.array(s.Matrix.hstack(f0,f1).T,dtype=float)
    sol = linprog(np.ones(len(P)), A_ub=-A.T, b_ub=np.zeros(len(rays)),
                  A_eq=eq,b_eq=[0,-1],bounds=(0,None),method="highs")
    if sol.success:
        h = s.Matrix([R(float(x)).limit_denominator(10**7) for x in sol.x])
        def valid(h):
            return f0.dot(h)==0 and f1.dot(h)==-1 and min(G.T*h)>=0
        if not valid(h):
            active = [g.T for g in rays if abs(float(np.dot(np.array(g,dtype=float).ravel(),sol.x)))<1e-8]
            E = s.Matrix.vstack(f0.T,f1.T,*active)
            h, free = E.gauss_jordan_solve(s.Matrix([0,-1]+[0]*len(active)))
            h = h.xreplace(dict.fromkeys(free,0))
        assert valid(h)
        values = list(G.T*h)
        print("h on normalized Schurs",sparse(h,list(map(name,P))))
        print("h(F0),h(F1),#zero,min_positive",h.dot(f0),h.dot(f1),values.count(0),min(x for x in values if x>0))
        for k in range(1,200):
            p = h.dot(F(R(1,2**k))[0])
            print("tau",2**k,"pairing",p)
            if p<0:
                return
        raise ArithmeticError("no negative dyadic pairing found")
    # Prove infeasibility by expressing F1 in cone(products) + span(F0).
    for maxlen in range(1,d+1):
        ids = [i for i,lbl in enumerate(labels)
               if len(lbl)<=maxlen and any(n.startswith("D") for n in lbl)]
        W = s.Matrix.hstack(*(rays[i] for i in ids), f0, -f0)
        names = [labels[i] for i in ids]+[("+F0",),("-F0",)]
        primal = linprog(np.ones(W.cols), A_eq=np.array(W,dtype=float),
                         b_eq=np.array(f1,dtype=float).ravel(),bounds=(0,None),method="highs")
        if not primal.success:
            continue
        I = list(map(int,np.flatnonzero(primal.x>1e-10)))
        T = W[:,I]
        x,free = T.gauss_jordan_solve(f1)
        x = x.xreplace(dict.fromkeys(free,0))
        assert min(x)>=0 and T*x==f1
        print("EXACT INFEASIBILITY: F1 equals",[(str(v),"*".join(names[i])) for i,v in zip(I,x) if v],flush=True)
        return
    raise ArithmeticError(("neither certificate recovered",sol.message))

for r in (2,3):
    run(r)
```

```python
from functools import cache, reduce
from itertools import permutations
from collections import Counter
from math import gcd, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

N = 9
Q = sp.Rational

@cache
def parts(d):
    return tuple((a,b,d-a-b) for a in range(d,-1,-1)
                 for b in range(min(a,d-a),-1,-1) if 0 <= d-a-b <= b)

@cache
def orbit(p):
    return tuple(sorted(set(permutations(p))))

def dominates(p,q):
    return p[0] >= q[0] and p[2] <= q[2]  # equal size, three variables

def primitive(v):
    den = lcm(*(int(sp.denom(x)) for x in v))
    w = tuple(int(den*x) for x in v)
    g = reduce(gcd,w,0)
    assert g
    return tuple(x//g for x in w)

def name(p):
    return ''.join(map(str,p))

@cache
def data(d):
    ps = parts(d)
    m = len(ps)
    E0 = [sum(a*(a-1) for a in p) for p in ps]
    B = sp.zeros(m)
    K = sp.zeros(m)
    for j,(a,b,c) in enumerate(ps):
        B[j,j] = 4*a+2*b
        for w in orbit(ps[j]):
            for i,h in ((0,1),(0,2),(1,2)):
                gap = w[i]-w[h]
                for r in range(1,gap):
                    z = list(w)
                    z[i] -= r
                    z[h] += r
                    if z[0] >= z[1] >= z[2]:
                        B[ps.index(tuple(z)),j] += 2*gap
        # Schur branching GL3 -> GL2 -> GL1.
        for i,(x,y,z) in enumerate(ps):
            K[i,j] = sum(1 for u in range(b,a+1)
                         if c <= x+y-u <= b and x+y-u <= x <= u)
    E = [E0[i]+B[i,i] for i in range(m)]
    assert (sp.diag(*E0)+B)*K == K*sp.diag(*E)
    dims = [sum(len(orbit(p))*K[i,j] for i,p in enumerate(ps)) for j in range(m)]
    assert dims == [(a-b+1)*(b-c+1)*(a-c+2)//2 for a,b,c in ps]
    T = sp.diag(*dims)*K.inv()  # monomial coefficients -> normalized Schur coordinates
    Hprime = K.inv()*B*K
    deriv = sp.zeros(m)
    for j in range(m):
        for i in range(m):
            if i != j and Hprime[i,j]:
                assert dominates(ps[j],ps[i]) and E[j] > E[i]
                deriv[i,j] = dims[i]*Hprime[i,j]/(dims[j]*(E[j]-E[i]))
        deriv[j,j] = -sum(deriv[:,j])
    edges = [(i,j) for i,p in enumerate(ps) for j,q in enumerate(ps)
             if i<j and dominates(p,q) and not any(
                 dominates(p,s) and dominates(s,q) for s in ps[i+1:j])]
    return K,dims,T,B,E0,deriv,edges

@cache
def jack(d,j,t):
    _,_,T,B,E0,_,_ = data(d)
    ps = parts(d)
    v = sp.zeros(len(ps),1)
    v[j] = 1
    E = [E0[i]+t*B[i,i] for i in range(len(ps))]
    for i in range(j+1,len(ps)):
        if dominates(ps[j],ps[i]):
            v[i] = t*sum(B[i,h]*v[h] for h in range(j,i))/(E[j]-E[i])
    assert (sp.diag(*E0)+t*B)*v == E[j]*v
    w = T*v
    return w/sum(w)

@cache
def mult_terms(d,e):
    dest = {p:i for i,p in enumerate(parts(d+e))}
    terms = []
    for i,p in enumerate(parts(d)):
        for j,q in enumerate(parts(e)):
            h = Counter()
            for a in orbit(p):
                for b in orbit(q):
                    v = tuple(x+y for x,y in zip(a,b))
                    if v in dest:
                        h[dest[v]] += 1
            terms.extend((i,j,k,n) for k,n in h.items())
    return terms

def mul(d,v,e,w):
    out = [0]*len(parts(d+e))
    for i,j,k,n in mult_terms(d,e):
        out[k] += n*v[i]*w[j]
    return tuple(out)

factors = []
for d in range(1,N+1):
    K,dims,_,_,_,_,edges = data(d)
    for i,p in enumerate(parts(d)):
        factors.append((d,primitive(K[:,i]),name(p)))
    for i,j in edges:
        factors.append((d,primitive(dims[j]*K[:,i]-dims[i]*K[:,j]),
                        name(parts(d)[i])+'>'+name(parts(d)[j])))

products = {d:{} for d in range(6,N+1)}
def visit(lo,d,v,word):
    if d in products:
        row = primitive(v)
        rec = products[d].setdefault(row,[word,0])
        rec[1] += 1
    for h in range(lo,len(factors)):
        e,w,s = factors[h]
        if d+e > N:
            break
        visit(h,d+e,mul(d,v,e,w),word+(s,))
visit(0,0,(1,),())

def exact_support(A,b,support):
    if not support:
        return None
    M = sp.Matrix.hstack(*(sp.Matrix(A[i]) for i in support))
    try:
        x,free = M.gauss_jordan_solve(b)
    except ValueError:
        return None
    x = x.subs(dict.fromkeys(free,0))
    if min(x) < 0 or M*x != b:
        return None
    return [(i,c) for i,c in zip(support,x) if c]

for d in range(6,N+1):
    ps = parts(d)
    m = len(ps)
    K,dims,T,B,E0,deriv,edges = data(d)
    gens,words,counts = [],[],[]
    for v,(w,c) in products[d].items():
        gens.append(primitive(T*sp.Matrix(v)))
        words.append('*'.join(w))
        counts.append(c)
    A = np.array(gens,dtype=float)
    A /= np.max(abs(A),axis=1)[:,None]
    focus = (ps.index((d-2,2,0)),ps.index((d-2,1,1)))
    assert focus in edges
    print("DEGREE",d,"partition order",ps,"products",sum(counts),"distinct rays",len(gens),flush=True)
    stats = Counter()
    for i,j in [focus]+[z for z in edges if z != focus]:
        b = deriv[:,i]-deriv[:,j]
        delta = sp.eye(m)[:,i]-sp.eye(m)[:,j]
        assert jack(d,i,Q(1))-jack(d,j,Q(1)) == delta
        if (i,j)==focus:
            print("focus D'(1)",list(b))
        eq = np.array(delta.T,dtype=float)
        f = np.array(list(b),dtype=float)
        res = linprog(f,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=eq,b_eq=[0.],
                      bounds=(0,1),method='highs')
        assert res.success
        cert = None
        if res.fun < -1e-10:
            for den in (100,10000,10000000):
                ell = sp.Matrix([Q(float(x)).limit_denominator(den) for x in res.x])
                if ell.dot(delta) or ell.dot(b)>=0:
                    continue
                ell = sp.Matrix(primitive(ell))
                vals = [sum(x*y for x,y in zip(ell,g)) for g in gens]
                if min(vals)>=0:
                    cert = ell,vals
                    break
            if cert is None:
                # Recover the exact LP vertex from numerically tight rows and box bounds.
                M = [list(delta)]
                rhs = [0]
                for h,x in enumerate(res.x):
                    if min(abs(x),abs(1-x))<1e-8:
                        M.append([int(r==h) for r in range(m)])
                        rhs.append(round(x))
                for h,z in enumerate(A@res.x):
                    if abs(z)<1e-9:
                        M.append(list(gens[h]))
                        rhs.append(0)
                inds = sp.Matrix(M).T.rref()[1]
                if len(inds)==m:
                    ell = sp.Matrix([M[h] for h in inds]).inv()*sp.Matrix([rhs[h] for h in inds])
                    ell = sp.Matrix(primitive(ell))
                    vals = [sum(x*y for x,y in zip(ell,g)) for g in gens]
                    if not ell.dot(delta) and ell.dot(b)<0 and min(vals)>=0:
                        cert = ell,vals
        if cert is not None:
            ell,vals = cert
            stats["separated"] += 1
            for r in range(1,100):
                t = 1+Q(1,2**r)
                u,v = jack(d,i,t),jack(d,j,t)
                value = ell.dot(u-v)
                if value<0:
                    print("COUNTEREXAMPLE",ps[i],ps[j],"L(S)=",list(ell),
                          "L(D1),L(Dprime)=",ell.dot(delta),ell.dot(b),
                          "tau",t,"L(Jlambda),L(Jmu),L(Dtau)=",ell.dot(u),ell.dot(v),value,
                          "raw product counts zero,positive=",
                          sum(c for c,z in zip(counts,vals) if z==0),
                          sum(c for c,z in zip(counts,vals) if z>0),
                          "primitive-ray min,max=",min(vals),max(vals),flush=True)
                    if stats["separated"]==1:
                        print("Jlambda, Jmu in normalized Schurs",list(u),list(v),flush=True)
                    break
            else:
                raise ArithmeticError("finite sign not found")
        else:
            # Farkas alternative: D' = sum c_g g - a D(1), c_g,a >= 0.
            more = gens+[tuple(-delta)]
            AA = np.column_stack((A.T,-eq.ravel()))
            pr = linprog(np.ones(len(more)),A_eq=AA,b_eq=f,bounds=(0,None),method='highs')
            rep = None
            if pr.success:
                for eps in (1e-9,1e-13,0):
                    rep = exact_support(more,b,[h for h,z in enumerate(pr.x) if z>eps])
                    if rep is not None:
                        break
            if rep is None:
                print("UNRESOLVED",ps[i],ps[j],"numeric dual objective",res.fun,flush=True)
                stats["unresolved"] += 1
            else:
                stats["exact tangent membership"] += 1
                if (i,j)==focus:
                    print("focus tangent certificate (primitive normalized-Schur rays):",
                          [(words[h] if h<len(words) else '-D(1)',str(c)) for h,c in rep],flush=True)
    print("degree summary",dict(stats),flush=True)
```

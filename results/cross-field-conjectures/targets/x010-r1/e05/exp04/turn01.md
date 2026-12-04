```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
targets = [(Q(1001376,91595), Q(4725,2617)),
           (Q(581472,52115), Q(2070,1489))]
normals = [(-7,-3), (-1,-2), (5,-3), (0,1)]

def dictionary(t):
    r = 8-4*t
    V = [(-s.Integer(9),s.Integer(7)), (-6+3*t/11,-7*t/11),
         (-3*t/13,-3-5*t/13), (s.Integer(6),s.Integer(7))]
    D = {}
    def add(x,label):
        x = tuple(s.radsimp(s.expand(y)) for y in x)
        D.setdefault(x,[]).append(label)
    z = s.Symbol('z')
    for i, h in enumerate(V):
        add(h, f'V{i}')
    for e, (a,b) in enumerate(zip(V,V[1:]+V[:1])):
        u,v = [a[k]+z*(b[k]-a[k]) for k in range(2)]
        nx,ny = normals[e]
        tests = [('u',u), ('v',v), ('N',nx*u+ny*r*v)]
        tests += [(f'H{i}',r*(u-h)*v-u*(v-k)) for i,(h,k) in enumerate(V)]
        for label, f in tests:
            f = s.Poly(f,z)
            if f.is_zero:
                continue
            for w in s.roots(f,z):
                if w.is_real and 0 <= w <= 1:
                    add((u.subs(z,w),v.subs(z,w)),f'E{e}:{label}')
    return r,D

def screen(X,r,T,old):
    n = len(X)
    edges = list(it.combinations(range(n),2))
    nv = n+len(edges)+int(not old)
    M = np.zeros((1+2*n,nv)); M[0,:n] = 1
    Y = np.array(X,dtype=float)
    for i in range(n):
        M[1+2*i:3+2*i,i] = -Y[i]*[1,float(r)]
    for k,(i,j) in enumerate(edges,n):
        M[1+2*i:3+2*i,k] = Y[i]-Y[j]
        M[1+2*j:3+2*j,k] = Y[j]-Y[i]
    H = np.zeros((2,nv)); H[:,:n] = (Y**2).T
    c = np.zeros(nv)
    rhs = np.r_[1.,np.zeros(2*n)]
    if old:
        # Demand the reported pair itself; no unrestricted frontier assumption.
        res = linprog(c,A_eq=np.vstack((M,H)),b_eq=np.r_[rhs,np.array(T,float)],
                      method='highs-ds')
    else:
        H[:,-1] = -np.array(T,float); c[-1] = -1
        res = linprog(c,A_eq=M,b_eq=rhs,A_ub=-H,b_ub=[0,0],method='highs-ds')
    if not res.success:
        return None
    masses = np.flatnonzero(res.x[:n]>1e-9).tolist()
    cable = [ij for k,ij in enumerate(edges,n) if res.x[k]>1e-9]
    tight = [0,1] if old else np.flatnonzero(abs(H@res.x)<1e-8).tolist()
    return masses,cable,tight,(1. if old else res.x[-1])

def certify(X,D,r,T,old,out):
    masses,cables,tight,guess = out
    sites = sorted(set(masses)|{i for ij in cables for i in ij})
    print('  used sites:',[(i,X[i],'/'.join(D[X[i]])) for i in sites])
    pvars = s.symbols('p:'+str(len(masses)))
    jvars = s.symbols('j:'+str(len(cables)))
    p = dict(zip(masses,pvars)); j = dict(zip(cables,jvars))
    g = s.Integer(1) if old else s.Symbol('g')
    variables = list(pvars+jvars)+([] if old else [g])
    eq = [sum(p.values())-1]
    for i in sites:
        for k,rate in enumerate([1,r]):
            eq.append(sum(w*(X[i][k]-X[b if a==i else a][k])
                          for (a,b),w in j.items() if i in (a,b))
                      -p.get(i,0)*rate*X[i][k])
    moments = [sum(w*X[i][k]**2 for i,w in p.items()) for k in range(2)]
    eq += [moments[k]-g*T[k] for k in tight]
    M,b = s.linear_eq_to_matrix(eq,variables)
    R,piv = M.row_join(b).to_DM(extension=True).rref()
    assert tuple(piv)==tuple(range(len(variables))), piv
    vals = list(R.to_Matrix()[:len(variables),-1])
    sol = dict(zip(variables,vals))
    clean = lambda q: s.factor(s.radsimp(q.subs(sol)))
    assert all(clean(q)==0 for q in eq)
    assert all(w>0 for w in vals)
    pp = {i:clean(w) for i,w in p.items()}
    jj = {ij:clean(w) for ij,w in j.items()}
    # Remove any massless relays before giving the witness.
    for i in set(sites)-set(masses):
        inc = [(b if a==i else a,w) for (a,b),w in jj.items() if i in (a,b)]
        total = sum(w for _,w in inc)
        for (a,w),(b,v) in it.combinations(inc,2):
            ij = tuple(sorted((a,b)))
            jj[ij] = s.factor(jj.get(ij,0)+w*v/total)
        jj = {ij:w for ij,w in jj.items() if i not in ij}
    def check(rate,c):
        assert sum(pp.values())==1 and all(v>=0 for v in c.values())
        for i in masses:
            for k,lam in enumerate((1,rate)):
                assert s.simplify(sum(w*(X[i][k]-X[b if a==i else a][k])
                                      for (a,b),w in c.items() if i in (a,b))
                                  -pp[i]*lam*X[i][k])==0
    check(r,jj)
    A,B = map(clean,moments)
    print('  exact masses',pp,'cables',jj)
    print('  exact (A,B)',(A,B),'dominates?',bool(A>=T[0] and B>=T[1]))
    if old:
        assert (A,B)==T
        theta = Q(13,14)
        reset = {(a,b):theta*jj.get((a,b),0)+(1-theta)*pp[a]*pp[b]
                 for a,b in it.combinations(sorted(masses),2)}
        check(Q(15,2),reset)
        print('  transported balance verified; theta =',theta)
    return A>=T[0] and B>=T[1]

for t in [Q(0),Q(1,8)]:
    r,D = dictionary(t)
    Xall = list(D)
    Xrat = [x for x in Xall if all(y.is_Rational for y in x)]
    print('\nt =',t,'rho =',r,'dictionary:',len(Xall),'sites,',len(Xrat),'rational',flush=True)
    for T in targets:
        print('target',T,flush=True)
        for label,X in [('rational subset',Xrat),('entire dictionary',Xall)]:
            out = screen(X,r,T,t==0)
            print(' ',label,'LP basis guide:',None if out is None else out[-1],flush=True)
            if out is None or (label=='rational subset' and out[-1]<1-1e-8):
                continue
            if certify(X,D,r,T,t==0,out):
                break
```

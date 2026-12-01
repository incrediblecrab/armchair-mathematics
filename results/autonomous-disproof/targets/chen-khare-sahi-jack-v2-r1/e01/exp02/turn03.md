```python
from functools import cache, reduce
from collections import Counter
from math import gcd, lcm, prod, factorial
import numpy as np
import sympy as S
from scipy.optimize import linprog

Q = S.Rational

@cache
def parts(d, cap=100):
    if not d:
        return ((),)
    return tuple((a,)+b for a in range(min(cap,d),0,-1) for b in parts(d-a,a))

def conj(p):
    return tuple(sum(x>=i for x in p) for i in range(1,max(p,default=0)+1))

def dom(a,b):
    return all(sum(a[:i])>=sum(b[:i]) for i in range(1,len(b)+1))

@cache
def down(p,r):
    k=len(p)
    beta=tuple(x+k-1-i for i,x in enumerate(p))
    ans={}
    for b in beta:
        c=b-r
        if c<0 or c in beta:
            continue
        moved=sorted((set(beta)-{b})|{c},reverse=True)
        a=tuple(v for i,z in enumerate(moved) if (v:=z+i+1-k)>0)
        ans[a]=(-1)**sum(c<x<b for x in beta)
    return ans

@cache
def gramprime(p,q):
    # <s_q, (sum_r p_r d/dp_r) s_p> at the ordinary Hall inner product.
    return sum(Q(sum(x*down(q,r).get(a,0) for a,x in down(p,r).items()),r)
               for r in range(1,sum(p)+1))

@cache
def dim(p,n):
    t=conj(p)
    return int(prod(Q(n+j-i,p[i]-j+t[j]-i-1)
                    for i in range(len(p)) for j in range(p[i])))

def prim(v):
    den=lcm(*(int(S.denom(x)) for x in v))
    v=tuple(int(x*den) for x in v)
    g=reduce(gcd,v,0)
    return tuple(x//g for x in v)

@cache
def pierre(e):
    if not e:
        return {():1}
    ds=Counter()
    for b in parts(sum(e)):
        for a,x in pierre(e[:-1]).items():
            if len(a)<=len(b) and all(0<=y-(a[i] if i<len(a) else 0)<=1
                                        for i,y in enumerate(b)):
                ds[b]+=x
    return dict(ds)

@cache
def base(n,d):
    ps=tuple(p for p in parts(d) if len(p)<=n)
    es=list(map(conj,ps))
    U=S.Matrix([[pierre(e).get(p,0) for e in es] for p in ps]).inv()
    dims=[dim(p,n) for p in ps]
    edges=[(i,j) for i,p in enumerate(ps) for j,q in enumerate(ps) if i<j and dom(p,q)
           and not any(dom(p,b) and dom(b,q) for b in ps[i+1:j])]
    fac=lambda v:{e:x for e,x in zip(es,prim(v)) if x}
    factors=[(d,fac(U[:,i])) for i in range(len(ps))]
    factors += [(d,fac(dims[j]*U[:,i]-dims[i]*U[:,j])) for i,j in edges]
    return ps,dims,edges,factors

@cache
def join(a,b):
    return tuple(sorted(a+b,reverse=True))

def products(n,d):
    ps,dims,_,_=base(n,d)
    factors=[f for k in range(1,d+1) for f in base(n,k)[3]]
    counts=Counter()
    def visit(lo,left,v):
        if not left:
            sv=Counter()
            for e,x in v.items():
                for p,y in pierre(e).items():
                    sv[p]+=x*y
            raw=tuple(sv[p]*h for p,h in zip(ps,dims))
            g=reduce(gcd,raw,0)
            counts[tuple(z//g for z in raw)]+=1
            return
        for h in range(lo,len(factors)):
            k,w=factors[h]
            if k>left:
                break
            u=Counter()
            for a,x in v.items():
                for b,y in w.items():
                    u[join(a,b)]+=x*y
            visit(h,left-k,{p:z for p,z in u.items() if z})
    visit(0,d,{():1})
    return counts

def derivative(p,ps,n):
    v=[gramprime(p,q)*Q(dim(q,n),dim(p,n)) if p!=q and dom(p,q) else 0 for q in ps]
    v[ps.index(p)]=-sum(v)
    return S.Matrix(v)

@cache
def chi(p,rho):
    if not rho:
        return int(not p)
    return sum(z*chi(a,rho[1:]) for a,z in down(p,rho[0]).items())

@cache
def jack(p,n,t):
    # Stable Hall Gram system, specializing the Schurs to n variables only at the end.
    ps=parts(sum(p))
    lo=[q for q in ps if p!=q and dom(p,q)]
    X=S.Matrix([[chi(q,r) for r in ps] for q in [p]+lo])
    z=lambda r:prod(a**k*factorial(k) for a,k in Counter(r).items())
    H=X*S.diag(*(t**(-len(r))/z(r) for r in ps))*X.T
    c=-H[1:,1:].inv()*H[1:,:1] if lo else []
    w=dict(zip([p]+lo,[1]+list(c)))
    u=S.Matrix([dim(q,n)*w.get(q,0) for q in ps if len(q)<=n])
    return u/sum(u)

def certify_primal(rows,b,x):
    for eps in (1e-10,0):
        ids=np.where(x>eps)[0]
        if not len(ids):
            return not any(b)
        M=S.Matrix.hstack(*(S.Matrix(rows[i]) for i in ids))
        try:
            v,pars=M.gauss_jordan_solve(b)
        except ValueError:
            continue
        v=v.subs(dict.fromkeys(pars,0))
        if min(v)>=0 and M*v==b:
            return True
    return False

def experiment(n,d):
    ps,dims,edges,_=base(n,d)
    counts=products(n,d)
    G=list(counts)
    m=len(ps)
    deriv=[derivative(p,ps,n) for p in ps]
    A=np.asarray(G,dtype=float)
    A/=np.max(abs(A),axis=1)[:,None]
    top=[next(i for i,x in enumerate(g) if x) for g in G]
    tested=0
    for i,j in edges:
        p,q=ps[i],ps[j]
        b=deriv[i]-deriv[j]
        delta=S.eye(m)[:,i]-S.eye(m)[:,j]
        ok=[h for h,g in enumerate(G) if not sum(g) and dom(p,ps[top[h]])]
        f=np.asarray(list(b),dtype=float)
        v=np.asarray(list(delta),dtype=float)
        M=np.column_stack((A[ok].T,-v))
        pr=linprog(np.ones(M.shape[1]),A_eq=M,b_eq=f,bounds=(0,None),method='highs')
        if pr.success and certify_primal([G[h] for h in ok]+[tuple(-delta)],b,pr.x):
            tested+=1
            continue
        du=linprog(f,A_ub=-A,b_ub=np.zeros(len(G)),A_eq=v[None,:],b_eq=[0.],
                   bounds=(0,1),method='highs')
        assert du.success
        if du.fun>=-1e-12:
            print("uncertified",n,p,q,du.fun,flush=True)
            continue
        def verify(w):
            if w.dot(b)>=0 or w.dot(delta):
                return
            ell=S.Matrix(prim(w))
            ints=list(map(int,ell))
            vals=[sum(x*y for x,y in zip(ints,g)) for g in G]
            if min(vals)<0:
                return
            for k in range(1,80):
                t=1+Q(1,2**k)
                u,z=jack(p,n,t),jack(q,n,t)
                value=ell.dot(u-z)
                if value<0:
                    print("COUNTEREXAMPLE n,d,p,q,tau",n,d,p,q,t)
                    print("normalized Schur basis",ps,"L",ints,"Dprime",list(b))
                    print("L(D1),L(Dprime)",ell.dot(delta),ell.dot(b))
                    print("normalized Jack vectors",list(u),list(z))
                    print("L(Jlambda), L(Jmu), L(Dtau)",ell.dot(u),ell.dot(z),value)
                    print("raw product count, zero, positive",sum(counts.values()),
                          sum(counts[g] for g,y in zip(G,vals) if not y),
                          sum(counts[g] for g,y in zip(G,vals) if y>0))
                    print("primitive ray count, min, max",len(G),min(vals),max(vals),flush=True)
                    return True
            raise ArithmeticError("finite sign not found")
        for den in (100,10000,10000000):
            if verify(S.Matrix([Q(float(x)).limit_denominator(den) for x in du.x])):
                return True
        R=[tuple(delta)]
        rhs=[0]
        for h,x in enumerate(du.x):
            if min(abs(x),abs(1-x))<1e-8:
                R.append(tuple(int(h==k) for k in range(m)))
                rhs.append(round(x))
        for h,z in enumerate(A@du.x):
            if abs(z)<1e-9:
                R.append(G[h])
                rhs.append(0)
        piv=S.Matrix(R).T.rref()[1]
        if len(piv)==m and verify(S.Matrix([R[h] for h in piv]).inv()*S.Matrix([rhs[h] for h in piv])):
            return True
        print("unreconstructed negative LP",n,p,q,du.fun,flush=True)
    print("n,d,number of products,rays,covers,exact tangent certificates",
          n,d,sum(counts.values()),len(G),len(edges),tested,flush=True)
    return False

ps=base(3,6)[0]
assert list(derivative((4,2),ps,3)-derivative((4,1,1),ps,3))==[
    0,0,-Q(37,60),Q(379,540),Q(5,27),-Q(8,27),Q(7,270)]
for n in (4,5,7,10,20):
    if any(experiment(n,d) for d in range(4,10)):
        break
```

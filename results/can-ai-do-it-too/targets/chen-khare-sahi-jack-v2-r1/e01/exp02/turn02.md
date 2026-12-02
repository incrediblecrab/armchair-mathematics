```python
from functools import cache, reduce
from itertools import accumulate
from collections import Counter
from math import gcd, lcm, factorial, prod, comb
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational

@cache
def parts(d, cap=None):
    if not d:
        return ((),)
    return tuple((a,)+p for a in range(min(d,cap or d),0,-1)
                 for p in parts(d-a,a))

def dom(a,b):
    return all(sum(a[:j]) >= sum(b[:j]) for j in range(1,len(a)+len(b)))

def conj(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p,default=0)+1))

@cache
def chars(p,rho):
    if not rho:
        return int(not p)
    r = rho[0]
    q = len(p)
    beta = tuple(p[i]+q-1-i for i in range(q))
    ans = 0
    for b in beta:
        c = b-r
        if c<0 or c in beta:
            continue
        moved = sorted((set(beta)-{b})|{c},reverse=True)
        nu = tuple(v for i,z in enumerate(moved) if (v:=z-(q-1-i))>0)
        ans += (-1)**sum(c<x<b for x in beta)*chars(nu,rho[1:])
    return ans

@cache
def stable(d):
    ps = parts(d)
    X = s.Matrix([[chars(p,r) for r in ps] for p in ps])
    z = [prod(i**k*factorial(k) for i,k in Counter(r).items()) for r in ps]
    assert X*s.diag(*(Q(1,a) for a in z))*X.T == s.eye(len(ps))
    # Minus the derivative of the Hall Gram matrix in the Schur basis at 1.
    C = X*s.diag(*(Q(len(r),a) for r,a in zip(ps,z)))*X.T
    return X,z,C

@cache
def dim(p,n):
    pc = conj(p)
    return int(prod(Q(n+j-i, p[i]-j+pc[j]-i-1)
                    for i in range(len(p)) for j in range(p[i])))

def primitive(v):
    den = lcm(*(int(s.denom(x)) for x in v))
    w = tuple(int(den*x) for x in v)
    g = reduce(gcd,w,0)
    assert g>0
    return tuple(x//g for x in w)

@cache
def vert(cols,n):
    if not cols:
        return {():1}
    h = cols[-1]
    result = Counter()
    for b in parts(sum(cols)):
        if len(b)>n:
            continue
        for a,k in vert(cols[:-1],n).items():
            if len(a)<=len(b) and all(0<=v-(a[i] if i<len(a) else 0)<=1
                                        for i,v in enumerate(b)):
                result[b] += k
    return dict(result)

@cache
def source(d,n):
    ps = tuple(p for p in parts(d) if len(p)<=n)
    es = [conj(p) for p in ps]
    V = s.Matrix([[vert(e,n).get(p,0) for e in es] for p in ps])
    U = V.inv()
    assert all(x.is_Integer for x in U)
    dims = [dim(p,n) for p in ps]
    edges = [(i,j) for i,p in enumerate(ps) for j,q in enumerate(ps)
             if i<j and dom(p,q) and not any(dom(p,b) and dom(b,q) for b in ps[i+1:j])]
    def fac(v):
        return {e:x for e,x in zip(es,primitive(v)) if x}
    factors = [(d,fac(U[:,i]),(p,)) for i,p in enumerate(ps)]
    factors += [(d,fac(dims[j]*U[:,i]-dims[i]*U[:,j]),(ps[i],ps[j])) for i,j in edges]
    return ps,dims,edges,factors

@cache
def emul(a,b):
    return tuple(sorted(a+b,reverse=True))

def multiply(v,w):
    out = Counter()
    for a,x in v.items():
        for b,y in w.items():
            out[emul(a,b)] += x*y
    return {p:z for p,z in out.items() if z}

def all_products(n,D):
    factors = [f for d in range(1,D+1) for f in source(d,n)[3]]
    layers = {d:{} for d in range(4,D+1)}
    def go(lo,d,v,word):
        if d>=4:
            g = reduce(gcd,v.values(),0)
            key = tuple(sorted((e,x//g) for e,x in v.items()))
            rec = layers[d].setdefault(key,[word,0])
            rec[1] += 1
        for h in range(lo,len(factors)):
            e,w,label = factors[h]
            if d+e>D:
                break
            go(h,d+e,multiply(v,w),word+(label,))
    go(0,0,{():1},())
    return layers

def derivative(p,ps,n):
    d = sum(p)
    full = parts(d)
    j = full.index(p)
    C = stable(d)[2]
    v = [C[full.index(a),j]*dim(a,n)/dim(p,n) if a!=p and dom(p,a) else 0 for a in ps]
    v[ps.index(p)] = -sum(v)
    return s.Matrix(v)

@cache
def normalized_jack(p,n,t):
    # Compute in >=d variables before specializing: invisible Schurs still
    # participate in the Hall orthogonality equations.
    d = sum(p)
    ps = parts(d)
    j = ps.index(p)
    X,z,_ = stable(d)
    H = X*s.diag(*(t**(-len(r))/a for r,a in zip(ps,z)))*X.T
    lower = [i for i,a in enumerate(ps) if a!=p and dom(p,a)]
    u = s.zeros(len(ps),1)
    u[j] = 1
    if lower:
        coeff = -H.extract(lower,lower).inv()*H.extract(lower,[j])
        for h,c in zip(lower,coeff):
            u[h] = c
    assert all((H*u)[h]==0 for h in range(j+1,len(ps)))
    w = s.Matrix([dim(a,n)*u[h] for h,a in enumerate(ps) if len(a)<=n])
    return w/sum(w)

def exact_primal(rows,indices,b):
    if not indices:
        return not any(b)
    M = s.Matrix.hstack(*(s.Matrix(rows[h]) for h in indices))
    try:
        x,free = M.gauss_jordan_solve(b)
    except ValueError:
        return False
    x = x.subs(dict.fromkeys(free,0))
    return min(x)>=0 and M*x==b

def reconstruct(x,A,gens,delta,b):
    def check(v):
        if not any(v) or v.dot(delta) or v.dot(b)>=0:
            return None
        v = s.Matrix(primitive(v))
        li = list(map(int,v))
        vals = [sum(a*z for a,z in zip(li,g)) for g in gens]
        return (v,vals) if min(vals)>=0 else None
    for den in (100,10000,10000000):
        ans = check(s.Matrix([Q(float(y)).limit_denominator(den) for y in x]))
        if ans:
            return ans
    m = len(x)
    rows = [list(delta)]
    rhs = [0]
    for i,y in enumerate(x):
        if min(abs(y),abs(1-y))<1e-8:
            rows.append([int(i==j) for j in range(m)])
            rhs.append(round(y))
    for h,y in enumerate(A@x):
        if abs(y)<1e-9:
            rows.append(gens[h])
            rhs.append(0)
    idx = s.Matrix(rows).T.rref()[1]
    if len(idx)==m:
        return check(s.Matrix([rows[h] for h in idx]).inv()*s.Matrix([rhs[h] for h in idx]))

def experiment(n,D):
    layers = all_products(n,D)
    for d,layer in layers.items():
        ps,dims,edges,_ = source(d,n)
        m = len(ps)
        gens,counts,diffs,tops = [],[],[],[]
        for key,(word,count) in layer.items():
            vec = Counter()
            for e,x in key:
                for p,z in vert(e,n).items():
                    vec[p] += x*z
            raw = tuple(vec[p]*h for p,h in zip(ps,dims))
            div = reduce(gcd,raw,0)
            v = tuple(x//div for x in raw)
            top = next(i for i,x in enumerate(v) if x)
            assert v[top]>0
            assert (sum(v)==0)==any(len(a)==2 for a in word)
            gens.append(v)
            counts.append(count)
            tops.append(ps[top])
            diffs.append(sum(v)==0)
        A = np.asarray(gens,dtype=float)
        A /= np.max(abs(A),axis=1)[:,None]
        deriv = [derivative(p,ps,n) for p in ps]
        verified = 0
        unresolved = []
        for i,j in edges:
            delta = s.eye(m)[:,i]-s.eye(m)[:,j]
            b = deriv[i]-deriv[j]
            f = np.array(list(b),dtype=float)
            g0 = np.array(list(delta),dtype=float)
            allowed = [h for h in range(len(gens)) if diffs[h] and dom(ps[i],tops[h])]
            mat = np.column_stack((A[allowed,:].T,-g0))
            pr = linprog(np.ones(mat.shape[1]),A_eq=mat,b_eq=f,bounds=(0,None),method='highs')
            if pr.success:
                rows = [gens[h] for h in allowed]+[tuple(-delta)]
                if any(exact_primal(rows,[h for h,y in enumerate(pr.x) if y>eps],b)
                       for eps in (1e-9,1e-13,0)):
                    verified += 1
                    continue
            du = linprog(f,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=g0[None,:],
                         b_eq=[0.],bounds=(0,1),method='highs')
            assert du.success
            cert = reconstruct(du.x,A,gens,delta,b) if du.fun < -1e-11 else None
            if cert is None:
                unresolved.append((ps[i],ps[j],du.fun))
                continue
            ell,vals = cert
            for r in range(1,80):
                t = 1+Q(1,2**r)
                u,v = normalized_jack(ps[i],n,t),normalized_jack(ps[j],n,t)
                value = ell.dot(u-v)
                if value<0:
                    print("COUNTEREXAMPLE n,d,lambda,mu,tau",n,d,ps[i],ps[j],t)
                    print("basis",ps,"L(S)",list(ell))
                    print("Dprime",list(b),"L(D1),L(Dprime)",ell.dot(delta),ell.dot(b))
                    print("Jlambda",list(u),"Jmu",list(v))
                    print("L values lambda,mu,difference",ell.dot(u),ell.dot(v),value)
                    print("products total,zero,positive",sum(counts),
                          sum(c for c,z in zip(counts,vals) if not z),
                          sum(c for c,z in zip(counts,vals) if z>0))
                    print("primitive product ray values histogram",sorted(Counter(vals).items()),flush=True)
                    return True
            raise ArithmeticError("negative derivative without finite witness")
        print("n,d,products,distinct rays,covers,exact tangent certificates",n,d,sum(counts),
              len(gens),len(edges),verified,"unresolved",unresolved,flush=True)
    return False

ps3 = source(6,3)[0]
assert list(derivative((4,2),ps3,3)-derivative((4,1,1),ps3,3)) == [
    0,0,-Q(37,60),Q(379,540),Q(5,27),-Q(8,27),Q(7,270)]
for n,D in ((4,9),(5,9),(6,9),(8,9),(12,9),(20,8)):
    if experiment(n,D):
        break
```

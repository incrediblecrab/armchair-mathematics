```python
from pathlib import Path
src = r'''
import numpy as np
from itertools import product, combinations
from math import gcd, comb, prod, lcm
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from scipy.optimize import linprog, minimize

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def primitive(a):
    g=gcd(*a)
    if not g: return None
    if next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)

def prefixes(k):
    R=list(product(*(range(a+1) for a in k)))
    planes={primitive(a) for a in product(*(range(-i,i+1) for i in k)) if min(a)<0<max(a)}
    planes.update([(1,0,0),(0,1,0),(0,0,1)])
    inc={a:set() for a in planes}
    for a,b in combinations(planes,2):
        x,y,z=a; u,v,w=b
        p=primitive((y*w-z*v,z*u-x*w,x*v-y*u))
        if p and min(p)>=0: inc[a].add(p);inc[b].add(p)
    M=1+3*max(k)**2
    orders=set()
    for a,vs in inc.items():
        vs=list(vs)
        if len(vs)<2: continue
        j=next(j for j in range(3) if vs[0][j]*sum(vs[1])!=vs[1][j]*sum(vs[0]))
        vs.sort(key=lambda v:F(v[j],sum(v)))
        for p,q in zip(vs,vs[1:]):
            for h in [-1,1]:
                d=tuple(M*(p[i]+q[i])+h*a[i] for i in range(3))
                if min(d)>0: orders.add(tuple(sorted(range(len(R)),key=lambda i:dot(R[i],d))))
    masks=set()
    for order in orders:
        m=0
        for i in order:
            m|=1<<i
            masks.add(m)
    units=[R.index(tuple(int(i==j) for j in range(3))) for i in range(3)]
    return R,sorted(m for m in masks if all(m>>j&1 for j in units))

def K(n,r,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,r-i)
               for i in range(max(0,r+h-n),min(h,r)+1))

class Screen:
    def __init__(self,k):
        self.k=k
        self.R,self.masks=prefixes(k)
        R=self.R
        H=[h for h in R if h<tuple(a-i for a,i in zip(k,h))]
        self.m=np.array([prod(comb(a,i) for a,i in zip(k,h)) for h in H],dtype=np.int64)
        self.L=np.array([[a-2*i for a,i in zip(k,h)] for h in H],dtype=np.int64)
        self.W=np.array([[prod(K(a,j,i) for a,j,i in zip(k,r,h)) for h in H] for r in R],
                        dtype=np.int64)

    def test(self,mask):
        R=self.R
        S=[r for i,r in enumerate(R) if mask>>i&1]
        A=[r for r in S if not any(all(i<=j for i,j in zip(r,s)) and r!=s for s in S)]
        M,L=self.m,self.L
        W=self.W[[i for i,r in enumerate(R) if sum(r)%2 and not(mask>>i&1)]]
        a=np.array(A,dtype=float)
        # B=128*b. B_j is divisible by 2^(8-d_j): in the {0,1}
        # multilinear expansion of the positive-output indicator, coefficients
        # are integers, and each term contributing to b_j has degree <= d_j.
        grid=tuple(2**(8-max(sum(r) for r in S if r[j])) for j in range(3))
        @lru_cache(None)
        def bound(d):
            c=L@d
            if len(W):
                res=linprog(-c,A_eq=W,b_eq=np.zeros(len(W)),bounds=list(zip(-M,M)),method="highs")
                assert res.success
                lam=np.rint(-res.eqlin.marginals*(1<<20)).astype(np.int64)
                # Recompute in Python integers: this is an upper bound for
                # ANY dual multipliers, irrespective of numerical LP status.
                num=sum(int(t)*abs((int(z)<<20)-sum(int(w)*int(v) for w,v in zip(row,lam)))
                        for t,z,row in zip(M,c,W.T))
                U=num//(1<<20)
            else:
                U=sum(int(t)*abs(int(z)) for t,z in zip(M,c))
            g=gcd(*(i*j for i,j in zip(d,grid)))
            return U//g*g

        def cs(v,r,D):
            # Cost signature r/D in conv(A); certify by clearing denominators.
            p=[i for i in range(3) if v[i]]
            if any(not r[i] for i in p): return False
            T=prod(r[i] for i in p)
            return sum(v[i]**2*D*(T//r[i]) for i in p)<=T*(128*v[3])**2

        @lru_cache(None)
        def certify(v):
            if any(cs(v,r,1) for r in A): return True,()
            b=np.array(v[:3],dtype=float)/(128*v[3])
            J=b>0
            aa=a[:,J]; bb=b[J]**2
            def fun(p):
                t=np.maximum(p@aa,1e-14)
                return sum(bb/t),-(aa@(bb/t**2))
            n=len(A)
            res=minimize(fun,np.ones(n)/n,jac=True,method="SLSQP",
                         bounds=[(0,1)]*n,constraints=[dict(type="eq",fun=lambda p:sum(p)-1,
                                                        jac=lambda p:np.ones(n))],
                         options=dict(ftol=1e-12,maxiter=80))
            p=np.maximum(res.x,0)
            for N in [16,1024,1048576]:
                w=[int(round(x*N)) for x in p]
                if not sum(w): continue
                r=tuple(sum(wi*t[j] for wi,t in zip(w,A)) for j in range(3))
                if cs(v,r,sum(w)): return True,()
            u=np.zeros(3);u[J]=b[J]/np.maximum(p@aa,1e-14)
            return False,tuple(u/max(u))

        def directions(x):
            if max(x)<=0: return
            x=np.maximum(np.array(x)/max(x),0)
            q=[F(float(z)).limit_denominator(60) for z in x]
            D=lcm(*(z.denominator for z in q))
            ds=[tuple(int(z*D) for z in q)]
            ds+= [tuple(int(round(z*N)) for z in x) for N in (1,2,3,4,8,16,64,256)]
            yield from dict.fromkeys(primitive(d) for d in ds)

        def separate(v):
            # Exact relaxed hull has support min_lam sum_h m_h |L_h.d-W_h.lam|.
            # Choose a promising nonnegative normal by maximizing separation.
            n=len(M); s=len(W); I=np.eye(n)
            D=np.column_stack((L,-W.T))
            pp=linprog(np.r_[-np.array(v[:3],dtype=float)/v[3], np.zeros(s), M],
                       A_ub=np.vstack((np.c_[D,-I],np.c_[-D,-I])),
                       b_ub=np.zeros(2*n),A_eq=[np.r_[np.ones(3),np.zeros(s+n)]],b_eq=[1],
                       bounds=[(0,1)]*3+[(None,None)]*s+[(0,None)]*n,method="highs")
            assert pp.success
            return directions(pp.x[:3])

        U=[int(x) for x in M@np.abs(L)]
        V={tuple(t)+(1,):frozenset(2*i+int(t[i]==U[i]) for i in range(3))
           for t in product(*[(0,h) for h in U])}
        done=set()
        for step in range(200):
            cut=None
            for v in V:
                if v in done: continue
                ok,u=certify(v)
                if ok:
                    done.add(v);continue
                for gen in (lambda:directions(u),lambda:separate(v)):
                    for d in gen():
                        h=bound(d)
                        if dot(d,v[:3])>h*v[3]:
                            cut=d+(-h,);break
                    if cut: break
                if cut: break
                return False,step,v,u
            if not cut: return True,step,None,None
            ev={v:dot(v,cut) for v in V}
            tag=6+step
            new={v:inc if ev[v]<0 else inc|{tag} for v,inc in V.items() if ev[v]<=0}
            for p in V:
                if ev[p]>=0: continue
                for q in V:
                    if ev[q]<=0: continue
                    shared=V[p]&V[q]
                    if len(shared)<2: continue
                    z=tuple(ev[q]*i-ev[p]*j for i,j in zip(p,q))
                    g=gcd(*z); z=tuple(x//g for x in z)
                    new[z]=new.get(z,frozenset())|shared|{tag}
            V=new
        return False,200,None,None
'''
exec(src)
path=Path("three_weight_screen_812b.py")
if not path.exists():
    with path.open("x") as f: f.write(src)

import time
k=(6,1,1)
E=Screen(k)
sw=[E.R.index((x,z,y)) for x,y,z in E.R]
rep=lambda m:min(m,sum(1<<j for i,j in enumerate(sw) if m>>i&1))
out={}
start=time.monotonic()
for m in sorted(set(map(rep,E.masks))):
    out[m]=E.test(m)
print("partition",k,"seconds",round(time.monotonic()-start,1),
      "representatives",len(out),"certified",sum(t[0] for t in out.values()))
print("all active prefixes by (max degree, certified):",
      sorted(Counter((max(sum(r) for i,r in enumerate(E.R) if m>>i&1),
                      out[rep(m)][0]) for m in E.masks).items()))
print("first unresolved (mask, cuts, homogeneous B vertex, suggested weight direction):",
      [(hex(m),)+t[1:] for m,t in out.items() if not t[0]][:12])
```

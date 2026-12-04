```python
from itertools import product, combinations, permutations
from math import gcd, comb, prod
from fractions import Fraction as F
from collections import Counter
import time, numpy as np
from scipy.optimize import linprog, minimize

# A minimal-arity strict winner must have all its singleton coefficients
# nonzero: if a_i=0, one of the two restrictions has at least the original
# objective on the remaining coordinates. Restriction preserves a down-set
# of allowed signatures. Reflect bits individually so all singletons are
# positive. Thus each bit in class j contributes at least one grid unit.
def dot(x,y): return sum(i*j for i,j in zip(x,y))
def prim(v):
    g=gcd(*v)
    if not g: return None
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def cross(a,b):
    x,y,z=a; u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u
def prefixes(k,R):
    planes={prim(a) for a in product(*(range(-i,i+1) for i in k)) if min(a)<0<max(a)}
    planes.update([(1,0,0),(0,1,0),(0,0,1)])
    inc={a:set() for a in planes}
    for a,b in combinations(planes,2):
        p=prim(cross(a,b))
        if p and min(p)>=0: inc[a].add(p);inc[b].add(p)
    masks=set()
    M=1+3*max(k)**2
    for a,ps in inc.items():
        vs=list(ps)
        if len(vs)<2: continue
        j=next(j for j in range(3) if vs[0][j]*sum(vs[1])!=vs[1][j]*sum(vs[0]))
        vs.sort(key=lambda v:F(v[j],sum(v)))
        for p,q in zip(vs,vs[1:]):
            for h in [-1,1]:
                d=tuple(M*(p[i]+q[i])+h*a[i] for i in range(3))
                if min(d)<=0: continue
                m=0
                for i in sorted(range(len(R)),key=lambda i:dot(R[i],d)):
                    m|=1<<i
                    masks.add(m)
    U=sum(1<<R.index(tuple(int(i==j) for j in range(3))) for i in range(3))
    return sorted(m for m in masks if m&U==U)
def K(n,r,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,r-i)
               for i in range(max(0,r+h-n),min(h,r)+1))

class Engine:
    def __init__(self,k):
        self.k=k
        R=self.R=list(product(*(range(n+1) for n in k)))
        H=[h for h in R if h<tuple(n-i for n,i in zip(k,h))]
        self.m=np.array([prod(comb(n,i) for n,i in zip(k,h)) for h in H])
        self.L=np.array([[n-2*i for n,i in zip(k,h)] for h in H])
        self.W=np.array([[prod(K(n,j,i) for n,j,i in zip(k,r,h)) for h in H] for r in R])
        masks=prefixes(k,R)
        maps=[[1<<R.index(tuple(r[i] for i in p)) for r in R]
              for p in permutations(range(3)) if tuple(k[i] for i in p)==k]
        self.mult=Counter(min(sum(b for i,b in enumerate(t) if m>>i&1) for t in maps)
                          for m in masks)
    def test(self,mask):
        k,R,M,L=self.k,self.R,self.m,self.L
        S=[r for i,r in enumerate(R) if mask>>i&1]
        A=[r for r in S if not any(all(i<=j for i,j in zip(r,s)) and r!=s for s in S)]
        a=np.array(A,dtype=float)
        W=self.W[[i for i,r in enumerate(R) if sum(r)%2 and not(mask>>i&1)]]
        G=tuple(2**(8-max(sum(r) for r in S if r[j])) for j in range(3))
        lo=tuple(i*g for i,g in zip(k,G))
        hi=tuple(int(x)//g*g for x,g in zip(M@np.abs(L),G))
        if any(l>h for l,h in zip(lo,hi)): return True,None
        # B=128*b. Layer differences vary in [-m,m]. For any dual
        # multipliers the integer evaluation below is an upper support bound.
        memo={}
        def bound(d):
            if d in memo: return memo[d]
            c=L@d
            N=2**20
            if len(W):
                res=linprog(-c,A_eq=W,b_eq=np.zeros(len(W)),bounds=list(zip(-M,M)),method="highs")
                assert res.success
                lam=[int(round(x*N)) for x in -res.eqlin.marginals]
                U=sum(int(m)*abs(int(z)*N-sum(int(w)*v for w,v in zip(row,lam)))
                      for m,z,row in zip(M,c,W.T))//N
            else: U=sum(int(m)*abs(int(z)) for m,z in zip(M,c))
            g=gcd(*(i*j for i,j in zip(d,G)))
            memo[d]=U//g*g
            return memo[d]
        def cs(v,r,D):
            ids=[j for j in range(3) if v[j]]
            if any(not r[j] for j in ids): return False
            T=prod(r[j] for j in ids)
            return sum(v[j]**2*D*(T//r[j]) for j in ids)<=T*(128*v[3])**2
        def certify(v):
            if any(cs(v,r,1) for r in A): return True,None
            b=np.array(v[:3],dtype=float)/(128*v[3])
            bb=b*b
            def fun(p):
                t=np.maximum(p@a,1e-14)
                return sum(bb/t),-(a@(bb/t**2))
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
                if cs(v,r,sum(w)): return True,None
            u=b/np.maximum(p@a,1e-14)
            return False,u/max(u)
        def dirs(x):
            if max(x)<=0: return []
            x=np.maximum(np.array(x)/max(x),0)
            return list(dict.fromkeys(prim(tuple(int(round(z*N)) for z in x))
                                      for N in (1,2,3,4,5,6,8,12,16,32,64,256)))
        def sep(v):
            n=len(M); s=len(W); I=np.eye(n)
            D=np.column_stack((L,-W.T))
            pp=linprog(np.r_[-np.array(v[:3],dtype=float)/v[3], np.zeros(s), M],
                       A_ub=np.vstack((np.c_[D,-I],np.c_[-D,-I])),
                       b_ub=np.zeros(2*n),A_eq=[np.r_[np.ones(3),np.zeros(s+n)]],b_eq=[1],
                       bounds=[(0,1)]*3+[(None,None)]*s+[(0,None)]*n,method="highs")
            assert pp.success
            return dirs(pp.x[:3])
        def clip(V,cut,tag):
            ev={v:dot(v,cut) for v in V}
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
            return new
        V={tuple(t)+(1,):frozenset(j for j in range(6) if t[j//2]==(lo,hi)[j%2][j//2])
           for t in product(*zip(lo,hi))}
        done=set()
        # Branch only on the three singleton grid coordinates, not on f.
        stack=[V]
        nodes=0
        while stack:
            V=stack.pop()
            nodes+=1
            if nodes>1500: return False,("limit",)
            for step in range(200):
                cut=None
                for v in V:
                    if v in done: continue
                    ok,u=certify(v)
                    if ok: done.add(v);continue
                    for gen in (lambda:dirs(u),lambda:sep(v)):
                        for d in gen():
                            h=bound(d)
                            if dot(d,v[:3])>h*v[3]:
                                cut=d+(-h,);break
                        if cut: break
                    if cut: break
                    jj=[j for j in range(3) if v[j]%(G[j]*v[3])]
                    if not jj: return False,v
                    j=max(jj,key=lambda j:G[j])
                    z=v[j]//(G[j]*v[3])*G[j]
                    e=tuple(int(i==j) for i in range(3))
                    tag=(nodes,step)
                    stack.append(clip(V,e+(-z,),tag))
                    stack.append(clip(V,tuple(-i for i in e)+(z+G[j],),tag))
                    break
                else: break
                if not cut: break
                V=clip(V,cut,(nodes,step))
            else: return False,("cuts",)
        return True,None

start=time.monotonic()
for k in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]:
    E=Engine(k)
    rem=Counter();fail=[];n=0
    for m,mult in sorted(E.mult.items()):
        ok,v=E.test(m)
        if not ok:
            degree=max(sum(r) for i,r in enumerate(E.R) if m>>i&1)
            rem[degree]+=mult
            fail.append((hex(m),v))
        n+=1
        if time.monotonic()-start>273: break
    print(k,"tested reps",n,"of",len(E.mult),"unresolved active prefixes by degree",
          sorted(rem.items()),"unresolved reps",len(fail),"examples",fail[:15],
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>273: break
```

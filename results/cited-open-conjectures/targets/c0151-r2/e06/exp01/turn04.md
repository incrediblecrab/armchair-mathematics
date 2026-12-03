```python
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
import random
import numpy as np
import sympy as sp

# All 36 bags are positive, so omega=4 and chi=7 throughout.
edges=list(combinations(range(9),2))
def ix(i,j): return edges.index(tuple(sorted((i,j))))
A=np.array([[int(set(e).isdisjoint(f)) for f in edges] for e in edges],dtype=object)
B=1-A
C=4*B-1
families={}
for k in (5,7,9):
    cyc=[ix(i,(i+1)%k) for i in range(k)]
    pairs=[ix(i,i+1) for i in range(k,9,2)]
    support=cyc+pairs
    families[k]=(cyc,pairs,[(i,j) for i,j in combinations(support,2) if A[i,j]])

def analyze(w,k):
    w=np.array(w,dtype=object)
    n=sum(w); d=B@w
    mass=n*n-w@d
    if 32*mass<=21*n*n: return
    delta=F(mass,n*n); target=F(9,16)
    # A transversal of the k-cycle edges plus the matching edges
    # requires ceil(k/2)+(9-k)/2=5 colors. Hence for ANY four-labeling,
    # even splitting bags, sum_e f_e/(w_i w_j)>=1 on this support.
    u=min(w[i]*w[j] for i,j in families[k][2])
    score_upper=F(3*n*n,8)-F(mass,2)-4*u
    L=lcm(*d); h=w*(L//d)
    Q=(C.T*h)@C; D=16*L
    y=Q@w
    mean=F(w@y,D*n*n)
    norm=F(w@(Q*Q)@w,D*D*n*n)
    cross=F(w@(A*Q)@w,D*n*n)
    v=2*(F(w@(y*y),D*D*n**3)-mean**2)
    c=2*(F((w*(n-d))@y,D*n**3)-delta*mean)
    # alpha=1-theta: Y_theta=M Y_0 M, M=P+alpha*(J/n),
    # P=I-J/n. Orthogonally separate constant, mixed, centered blocks.
    q0=norm-v-mean**2
    c0=cross-c-delta*mean
    def at(a):
        s=q0+a*a*v+a**4*mean**2
        b=c0+a*c+a*a*delta*mean
        t=max(F(0),-b/s) if s else F(0)
        return target-delta-2*t*b-t*t*s, t
    raw=target-delta-2*cross-norm
    sc,t0=at(F(1)); centered,t1=at(F(0))
    best,z,t=max((sc,F(0),t0),(centered,F(1),t1))
    if best<0:
        best,z,t=max((sl,1-a,tt) for a in map(lambda j:F(j,16),range(17))
                     for sl,tt in [at(a)])
    return (raw,sc,centered,best,z,t,delta,score_upper,
            (q0,v,mean**2,c0,c,delta*mean))

rng=random.Random(243637)
cases={}
for k,(cyc,pairs,_) in families.items():
    for a in (4,8,12,16,24,32,48,64,96,128,192,256,384,512,1024):
        for bp in range(3,34,2) if pairs else (8,):
            for cq in ([bp, max(2,bp//2),2*bp] if len(pairs)==2 else [bp]):
                w=[1]*36
                for j in cyc: w[j]=a
                for j,p in zip(pairs,(bp,cq)): w[j]=max(1,(a*p+4)//8)
                cases.setdefault(tuple(w),(k,'symmetric'))
    for rep in range(1800):
        a=rng.choice([9,16,32,64,128,256,512])
        w=[1]*36
        for j in cyc: w[j]=max(1,a*rng.randrange(2,20)//10)
        for j in pairs: w[j]=max(1,a*rng.randrange(5,35)//10)
        if rep%4==0:
            for j in rng.sample(range(36),4): w[j]+=rng.randint(1,a)
        cases.setdefault(tuple(w),(k,'perturbed'))

stats={}; simplest={}; worst={}; disputed=0
for w,(k,grp) in cases.items():
    out=analyze(w,k)
    if out is None: continue
    raw,sc,cent,best,z,t,delta,U,co=out
    for screen in ['density']+(['all-labels'] if U<0 else []):
        key=(k,grp,screen); st=stats.setdefault(key,[0]*6)
        for j,inc in enumerate([1,raw<0,sc<0,cent<0,best<0,raw<0 and delta>F(45,64)]):
            st[j]+=inc
        for name,val in [('fixed',raw),('scale',sc),('degree-centered',cent),('adaptive',best)]:
            if val<0:
                crit=(sum(w),len(set(w)),w)
                kk=(screen,name)
                if kk not in simplest or crit<simplest[kk][0]:
                    simplest[kk]=(crit,k,w,out)
            if screen=='all-labels':
                if name not in worst or val<worst[name][0]:
                    worst[name]=(val,k,w,out)
    if best<0:
        x=sp.symbols('x')
        q0,v,m2,c0,c,dm=co
        f=sp.Poly((c0+c*x+dm*x*x)**2-(delta-F(9,16))*(q0+v*x*x+m2*x**4),x)
        if f.eval(0)<0 and f.eval(1)<0 and f.count_roots(0,1)==0:
            print("ALL theta,t FAIL",k,w,"delta",delta,"U",U,
                  "quartic primitive ascending",f.clear_denoms(convert=True)[1].primitive()[1].all_coeffs()[::-1],
                  flush=True)
            break
        disputed+=1
for key,s in stats.items():
    print(key,"eligible/fix-/scale-/center-/grid-/fix-above45/64:",s)
def show(k,w,out):
    raw,sc,cent,best,z,t,delta,U,co=out
    cyc,pairs,_=families[k]
    print("cycle weights",[w[i] for i in cyc],"pair weights",[w[i] for i in pairs],
          "other nonunit",[(edges[i],v) for i,v in enumerate(w) if i not in cyc+pairs and v!=1],
          "n",sum(w),"delta",delta,"all-label upper",U)
    print("slack floors /10^9: fixed, scale, centered, adaptive",
          [s*10**9//1 for s in (raw,sc,cent,best)],"theta",z)
for key,(_,k,w,out) in sorted(simplest.items()):
    print("SMALLEST",key); show(k,w,out)
for name,(_,k,w,out) in worst.items():
    print("WORST ALL-LABEL",name); show(k,w,out)
print("grid-only unresolved",disputed)
```

```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

E=[(u,u^(1<<i)) for u in range(8) for i in range(3) if not(u>>i&1)]
mid={e:8+i for i,e in enumerate(E)}
faces=[]
for i in range(3):
    a,b=[1<<j for j in range(3) if j!=i]
    for v in (0,1<<i):
        c=[v,v^a,v^a^b,v^b,v]
        faces.append(sum(([u,mid[tuple(sorted((u,w)))]] for u,w in zip(c,c[1:])),[]))
rim=[t for t in range(256) if not(t&(((t<<1)|(t>>7))&255))]
D4=[[(h+s*i)%8 for i in range(8)] for h in range(0,8,2) for s in (-1,1)]
orb={t:[sum(((t>>v)&1)<<i for i,v in enumerate(f)) for f in D4] for t in rim}
profiles={}
for c in range(256):
    free=sum(1<<(8+i) for i,(u,v) in enumerate(E) if not(c&((1<<u)|(1<<v))))
    z=free
    while True:
        ts=Counter()
        for f in faces:
            t=sum((((c|z)>>v)&1)<<i for i,v in enumerate(f))
            ts.update(orb[t])
        profiles.setdefault(tuple(ts[t] for t in rim),c|z)
        if not z:break
        z=(z-1)&free
Q=list(profiles)
def mins(V):
    A=V.copy()
    for i in range(V.ndim):
        v,a=V.swapaxes(0,i),A.swapaxes(0,i)
        a[2:] &= ~v[:-2]
    return np.argwhere(A)+1
g=np.indices((5,)*8,dtype=np.int16)+1
V=np.ones((5,)*8,bool)
for i,j in combinations(range(8),2):
    l=g[i]+g[j]+min(j-i,8+i-j)
    V &= (l%2==0)|(l>=9)
HH=sorted({min(tuple(int(r[i]) for i in f) for f in D4) for r in mins(V)})
del g,V
sp=[(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(4,5)]
ed=[(0,1),(1,2),(2,3),(3,0)]+sp
adj=[[] for _ in range(6)]
for i,(a,b) in enumerate(ed):adj[a].append((b,i));adj[b].append((a,i))
C=set()
def dfs(a,b,seen,path):
    for c,e in adj[b]:
        if c==a and len(path)>=2:C.add(tuple(sorted(path+[e])))
        elif c>a and c not in seen:dfs(a,c,seen|{c},path+[e])
for a in range(6):dfs(a,a,{a},[])
g=np.indices((5,)*7,dtype=np.int16)+1
V=np.ones((5,)*7,bool)
for cyc in C:
    l=sum(2 if i<4 else g[i-4] for i in cyc)
    V &= (l%2==0)|(l>=9)
maps=[]
for a,b in product(range(2),repeat=2):
    f=([2,1,0,3] if a else [0,1,2,3])+[4+b,5-b]
    if b:f[1],f[3]=f[3],f[1]
    maps.append([next(i for i,e in enumerate(sp) if set(e)=={f[u],f[v]}) for u,v in sp])
TT=sorted({min(tuple(int(r[i]) for i in f) for f in maps) for r in mins(V)})
del g,V
R={t:i+1 for i,t in enumerate(rim)}
RC={t:1+len(R)+t for t in range(16)}
ns=1+len(R)+len(RC)
assert len(Q)==343 and len(HH)==121 and len(TT)==268 and ns==64
def corners(t):return sum(((t>>(2*i))&1)<<i for i in range(4))
base=[]
for i,t in enumerate(rim):
    base.append(([(R[t],-1)]+[(ns+j,q[i]) for j,q in enumerate(Q) if q[i]],0))
base.append(([(j,1) for j in R.values()],1))
for b in (0,1):base.append(([(0,-1)]+[(j,1) for t,j in R.items() if t>>b&1],0))
for a,j in RC.items():base.append(([(j,-1)]+[(v,1) for t,v in R.items() if corners(t)==a],0))

def mat(rows,n):
    ii=[];jj=[];vv=[]
    for i,(terms,b) in enumerate(rows):
        for j,v in terms:ii.append(i);jj.append(j);vv.append(v)
    return coo_matrix((vv,(ii,jj)),shape=(len(rows),n),dtype=np.int64).tocsr()
class Disk:
    def __init__(self,H,r):
        self.H,self.r=H,r
        T=R if H else RC
        zz=[(t,b) for t in T for b in ((1,) if H else (1,2,3))]
        self.m=len(zz)
        z={tb:ns+i for i,tb in enumerate(zz)}
        eq=[];ub=[]
        for t in T:
            ub.append(([(T[t],-1)]+[(j,1) for (a,b),j in z.items() if a==t],0))
        for i in range(1 if H else 2):
            eq.append(([(0,-1)]+[(j,1) for (a,b),j in z.items() if b>>i&1],0))
        for i,l in enumerate(r):
            if H:ones=[j for (a,b),j in z.items() if a>>i&1]
            else:
                u,v=sp[i]
                ones=[j for (a,b),j in z.items() if (b>>(u-4)&1) and
                      ((a>>v&1) if v<4 else (b>>(v-4)&1))]
            h=l//2
            ub.append(([(0,2*h+int(l%2==0))]+[(j,1 if l%2 else -1) for j in ones],h))
        self.eq,self.ub=eq,ub
        A,B=mat(eq,ns+self.m),mat(ub,ns+self.m)
        self.e,self.u=A[:,:ns],B[:,:ns]
        self.be=np.array([b for _,b in eq]);self.bu=np.array([b for _,b in ub])
        # Last local variable measures violation of the path bounds only.
        self.A=np.column_stack((A[:,ns:].toarray(),np.zeros(len(eq))))
        self.B=np.column_stack((B[:,ns:].toarray(),[0]*len(T)+[-1]*len(r)))
        self.c=np.r_[np.zeros(self.m),1]
    def solve(self,y,scale=1):
        res=linprog(self.c,A_ub=self.B,b_ub=self.bu*scale-self.u@y,
                    A_eq=self.A,b_eq=self.be*scale-self.e@y,method="highs-ds")
        assert res.success,res.message
        return res.fun,res.x[:-1]
disks=[Disk(H,r) for H,rows in ((True,HH),(False,TT)) for r in rows]

def master(active):
    n=ns+len(Q);eq=base.copy();ub=[]
    for i in active:
        D=disks[i]
        for rows,out in ((D.eq,eq),(D.ub,ub)):
            for terms,b in rows:
                out.append(([(j if j<ns else n+j-ns,v) for j,v in terms],b))
        n+=D.m
    A,B=mat(eq,n),mat(ub,n)
    c=np.zeros(n);c[0]=-1
    sol=linprog(c,A_ub=B if ub else None,b_ub=[b for _,b in ub] if ub else None,
                A_eq=A,b_eq=[b for _,b in eq],method="highs-ds")
    assert sol.success,sol.message
    return sol,eq,ub,c
active=[]
while True:
    res,eq,ub,c=master(active)
    bad=[]
    for i,D in enumerate(disks):
        if i not in active:
            v,_=D.solve(res.x[:ns])
            if v>1e-8:bad.append((v,i))
    print("active, master p, violated:",len(active),res.x[0],len(bad),flush=True)
    if not bad:break
    for H in (True,False):
        active.extend(i for _,i in sorted((p for p in bad if disks[p[1]].H==H),reverse=True)[:4])

def rat(v):return F(float(v)).limit_denominator(1000000)
def check(rows,x,eq):
    for terms,b in rows:
        lhs=sum(v*x[j] for j,v in terms)
        if (lhs!=b if eq else lhs>b):return False
    return True
x=list(map(rat,res.x))
assert min(x)>=0 and check(eq,x,True) and check(ub,x,False)
ye=list(map(rat,res.eqlin.marginals));yu=list(map(rat,res.ineqlin.marginals))
col=[F(0)]*len(c)
for (terms,b),y in zip(eq+ub,ye+yu):
    if y:
        for j,v in terms:col[j]+=v*y
dual=-sum(y*b for (_,b),y in zip(eq+ub,ye+yu))
assert all(y<=0 for y in yu) and all(v<=int(t) for v,t in zip(col,c)) and dual==x[0]
print("certified restricted primal and dual:",x[0],dual,
      "active disks:",[(("H" if disks[i].H else "T"),disks[i].r) for i in active],flush=True)

# Recheck every disk with integer-scaled shared trace masses, reconstruct
# local rational splits, and compare every constraint using exact arithmetic.
y=x[:ns]
den=lcm(*(v.denominator for v in y))
Y=np.array([int(v*den) for v in y],dtype=np.int64)
den_local=1
for D in disks:
    slack,z=D.solve(Y,den)
    zz=[rat(v)/den for v in z]
    assert min(zz)>=0 and check(D.eq,y+zz,True) and check(D.ub,y+zz,False),(D.r,slack)
    den_local=lcm(den_local,*(v.denominator for v in zz))
print("universal optimum p; reciprocal; difference from 3/7:",x[0],1/x[0],x[0]-F(3,7))
print("exact verified disk counts H/T and common local denominator:",len(HH),len(TT),den_local)
print("20-bit scaffold orbit representatives and probability masses:",
      [(hex(profiles[q]),str(48*x[ns+j])) for j,q in enumerate(Q) if x[ns+j]])
print("positive rim probabilities:",[(hex(t),str(y[j])) for t,j in R.items() if y[j]])
```

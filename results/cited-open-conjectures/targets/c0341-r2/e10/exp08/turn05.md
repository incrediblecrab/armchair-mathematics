```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Stronger test: can ONE cube-symmetric rational distribution on the
# bisected scaffold extend to EVERY local disk, without choosing a
# scaffold coloring in response to the six disk types?
edges = [(v,v^(1<<i)) for v in range(8) for i in range(3) if not v&(1<<i)]
mid = {tuple(sorted(e)):8+i for i,e in enumerate(edges)}
faces = []
for i in range(3):
    a,b = [1<<j for j in range(3) if j!=i]
    for v in (0,1<<i):
        c = [v,v^a,v^a^b,v^b,v]
        faces.append(sum(([u,mid[tuple(sorted((u,w)))]] for u,w in zip(c,c[1:])),[]))
rim = [t for t in range(256) if not(t&(((t<<1)|(t>>7))&255))]
def act(t,h,s):
    return sum(((t>>((h+s*i)%8))&1)<<i for i in range(8))
orb = {t:tuple(act(t,h,s) for h in range(0,8,2) for s in (-1,1)) for t in rim}
profiles = {}
for c in range(256):
    free = sum(1<<(8+i) for i,(u,v) in enumerate(edges) if not(c&((1<<u)|(1<<v))))
    z = free
    while True:
        m = c|z
        ts = Counter()
        for f in faces:
            t = sum(((m>>v)&1)<<i for i,v in enumerate(f))
            ts.update(orb[t])
        profiles.setdefault(tuple(ts[t] for t in rim),m)
        if not z: break
        z = (z-1)&free
Q = list(profiles)
print("independent rim traces and distinct symmetrized scaffold profiles:",len(rim),len(Q),flush=True)

def minimal(V):
    A=V.copy()
    for i in range(V.ndim):
        v,a=V.swapaxes(0,i),A.swapaxes(0,i)
        a[2:] &= ~v[:-2]
    return [tuple(map(int,r)) for r in np.argwhere(A)+1]
g=np.indices((5,)*8,dtype=np.int16)+1
V=np.ones((5,)*8,bool)
for i,j in combinations(range(8),2):
    l=g[i]+g[j]+min(j-i,8+i-j)
    V &= (l%2==0)|(l>=9)
HH=sorted({min(tuple(r[(h+s*i)%8] for i in range(8)) for h in range(0,8,2)
               for s in (-1,1)) for r in minimal(V)})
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
TT=sorted({min(tuple(r[i] for i in f) for f in maps) for r in minimal(V)})
del g,V
print("symmetry-inequivalent minimal local LPs H/T:",len(HH),len(TT),flush=True)

class Rows:
    def __init__(self):self.I=[];self.J=[];self.V=[];self.b=[]
    def add(self,terms,rhs=0):
        i=len(self.b);self.b.append(rhs)
        for j,v in terms:
            if v:self.I.append(i);self.J.append(j);self.V.append(v)
    def matrix(self,n):
        return coo_matrix((self.V,(self.I,self.J)),shape=(len(self.b),n),dtype=np.int64).tocsr()
eq,ub=Rows(),Rows()
P=0
R={t:i+1 for i,t in enumerate(rim)}
RC={t:i+1+len(R) for i in range(16)}
n=1+len(R)+len(RC)
start=n;n+=len(Q)
# Profile coefficients are 48 times the actual trace probabilities.
for i,t in enumerate(rim):
    eq.add([(R[t],-1)]+[(start+j,q[i]) for j,q in enumerate(Q)])
eq.add([(R[t],1) for t in rim],1)
for b in (0,1):eq.add([(R[t],1) for t in rim if t>>b&1]+[(P,-1)])
def corners(t):return sum(((t>>(2*i))&1)<<i for i in range(4))
for a in RC:eq.add([(RC[a],-1)]+[(R[t],1) for t in rim if corners(t)==a])

# Total mass is 1, each vertex marginal p. On a path of length 2h
# require intersection >= p-h(1-2p); on length 2h+1 require <=h(1-2p).
def path(variables,l):
    h=l//2
    ub.add([(j,1 if l%2 else -1) for j in variables]+[(P,2*h+(l%2==0))],h)
for r in HH:
    z={t:n+j for j,t in enumerate(rim)};n+=len(rim)
    for t in rim:ub.add([(z[t],1),(R[t],-1)])
    eq.add([(P,-1)]+[(j,1) for j in z.values()])
    for i,l in enumerate(r):path([j for t,j in z.items() if t>>i&1],l)
for r in TT:
    z={(t,b):n+3*t+b-1 for t in RC for b in (1,2,3)};n+=len(z)
    for t in RC:ub.add([(z[t,b],1) for b in (1,2,3)]+[(RC[t],-1)])
    for i in (0,1):eq.add([(P,-1)]+[(j,1) for (t,b),j in z.items() if b>>i&1])
    for (u,v),l in zip(sp,r):
        path([j for (t,b),j in z.items() if (b>>(u-4)&1) and
              ((t>>v&1) if v<4 else (b>>(v-4)&1))],l)
A,B=eq.matrix(n),ub.matrix(n)
c=np.zeros(n,dtype=int);c[P]=-1
print("universal LP variables/equalities/inequalities:",n,A.shape[0],B.shape[0],flush=True)
res=linprog(c,A_ub=B,b_ub=ub.b,A_eq=A,b_eq=eq.b,method="highs-ipm",
            options={"time_limit":185})
print("solver status",res.status,res.message,flush=True)
if res.success:
    def rat(x):return Fraction(float(x)).limit_denominator(100000)
    def scale(xs):
        f=[rat(x) for x in xs]
        d=1
        for v in set(f):d=lcm(d,v.denominator)
        return d,[v.numerator*(d//v.denominator) for v in f]
    def mv(M,x):
        M=M.tocoo(); y=[0]*M.shape[0]
        for i,j,v in zip(M.row,M.col,M.data):
            if x[j]:y[i]+=int(v)*x[j]
        return y
    d,x=scale(res.x)
    primal=(min(x)>=0 and mv(A,x)==[b*d for b in eq.b] and
            all(a<=b*d for a,b in zip(mv(B,x),ub.b)))
    e,y=scale(np.r_[res.eqlin.marginals,res.ineqlin.marginals])
    ye,yu=y[:len(eq.b)],y[len(eq.b):]
    dual=(max(yu)<=0 and all(a+b<=int(t)*e for a,b,t in zip(mv(A.T,ye),mv(B.T,yu),c)))
    bound=-Fraction(sum(a*b for a,b in zip(ye,eq.b))+sum(a*b for a,b in zip(yu,ub.b)),e)
    print("exact reconstructed primal/dual valid?",primal,dual,"p and upper bound",Fraction(x[P],d),bound)
    print("proposed scaffold mixture (20-bit independent set, orbit mass):",
          [(hex(profiles[q]),str(Fraction(48*x[start+i],d))) for i,q in enumerate(Q) if x[start+i]])
    print("nonzero equality/inequality dual coefficients:",sum(bool(a) for a in ye),sum(bool(a) for a in yu))
```

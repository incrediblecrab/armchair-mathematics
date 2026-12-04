```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ALL=(1<<84)-1
ei={frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
stars=[]
eq=[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    assert not np.any(np.array(dirs).T@R[sp])
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        eq.append(z)
walls=[[tuple(l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(1<<l for j,e in enumerate(w) if not m>>j&1 for l in e)
         for m in range(128)] for w in walls]
def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        old=u
        for st,cs in stars:
            v=u&st
            if v and v!=st:
                t=0
                for c in cs:
                    if c&v==c: t|=c
                u&=~(v^t)
        if u==old: return u
def egcd(a,b):
    if not b: return abs(a),1 if a>0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
r2=[pack(r!=0) for r in R]
@lru_cache(maxsize=4096)
def geom(u):
    rows=list(bits(ALL^u))
    E=D[rows].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        rr,cc=np.where(abs(E)==1)
        if len(rr):
            i,j=int(rr[0]),int(cc[0])
            r=E[i]*E[i,j]
            keep=np.arange(E.shape[1])!=j
            B=B[:,keep]-B[:,j,None]*r[None,keep]
            E=E[:,keep]-E[:,j,None]*r[None,keep]
        else:
            i=int(np.where(np.any(E!=0,axis=1))[0][0])
            nz=np.flatnonzero(E[i])
            j=int(nz[0])
            for t in nz[1:]:
                a,b=int(E[i,j]),int(E[i,t])
                g,x,y=egcd(a,b)
                U=np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
                assert x*(a//g)+y*(b//g)==1
                for M in (E,B): M[:,[j,t]]=M[:,[j,t]]@U
            E=np.delete(E,j,axis=1)
            B=np.delete(B,j,axis=1)
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert not np.any(A[rows])
    piv={}
    for i in rows:
        v=r2[i]
        while v:
            k=v.bit_length()
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    return A,B,42-len(piv)-B.shape[1]

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g>1 else tuple(v)
def dependence(N,zero):
    F={N[i]:1<<i for i in zero}
    for v,m in F.items():
        w=tuple(-x for x in v)
        if w in F: return m|F[w]
    while F:
        d=len(next(iter(F)))
        j=min(range(d),key=lambda j:sum(v[j]>0 for v in F)*sum(v[j]<0 for v in F))
        pos=[(v,m) for v,m in F.items() if v[j]>0]
        neg=[(v,m) for v,m in F.items() if v[j]<0]
        rest={v[:j]+v[j+1:]:m for v,m in F.items() if not v[j]}
        if len(pos)*len(neg)>3000: return -1
        for v,m in pos:
            for w,n in neg:
                t=primitive([-w[j]*v[i]+v[j]*w[i] for i in range(d) if i!=j])
                h=m|n
                if not any(t): return h
                opp=tuple(-x for x in t)
                if opp in rest: return h|rest[opp]
                old=rest.get(t)
                if old is None or h.bit_count()<old.bit_count(): rest[t]=h
        F=rest
    return 0

def lit(i,h): return 1+int(i)+(h-1)*84
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
for a,b,c,d in eq:
    for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
        for x,y in product(range(3),repeat=2):
            lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
            for k in range(max(1,x+y-1),min(2,x+y)+1):
                base.append(lo+[lit(c,k),lit(d,x+y+1-k)])
@lru_cache(None)
def grid(d,r):
    V=np.array(list(product(range(-r,r+1),repeat=d)),dtype=np.int64)
    return V[np.any(V,axis=1)]
def demand_vectors(A,B,r):
    V=grid(A.shape[1],r)
    Y=-(V@A.T)
    ok=np.max(Y,axis=1)<=2
    Y=Y[ok]
    Z=V[ok]@B.T
    weights=(Y>0).sum(axis=1)+2*(Y==2).sum(axis=1)
    order=np.argsort(weights,kind="stable")
    return Y[order],Z[order]

# All batches and all gap patterns use the same physical move coordinates.
# A flag for a move is forced by its thresholds, and there is ONE global
# incremental at-most-two counter for distinct moves within a solver shard.
phys={}
def record(dem,z):
    key=tuple(map(int,z))
    if key not in phys:
        assert any(key) and np.array_equal(dem,-(D@z))
        phys[key]=tuple(lit(j,int(dem[j])) for j in np.flatnonzero(dem>0))
        assert phys[key]
    return key

class Shard:
    def __init__(self):
        self.sol=Solver(name="g4",bootstrap_with=base)
        self.top=168
        self.prev=None
        self.installed=set()
    def new(self):
        self.top+=1
        return self.top
    def add(self,c): self.sol.add_clause(c)
    def move(self,key):
        if key in self.installed: return
        self.installed.add(key)
        req=phys[key]
        f,a,b=self.new(),self.new(),self.new()
        self.add([f]+[-l for l in req])
        self.add([-f,a])
        if self.prev:
            x,y=self.prev
            self.add([-x,a])
            self.add([-y,b])
            self.add([-x,-f,b])
            self.add([-y,-f])
        self.prev=(a,b)
    def check(self,q,u,A,B):
        sel=self.new()
        try: return self._check(sel,q,u,A,B)
        finally: self.add([-sel])
    def _check(self,sel,q,u,A,B):
        ass=[sel]+[-lit(i,1) for i in bits(ALL^u)]
        for s,m in enumerate(q):
            for j in bits(m): self.add([-sel]+[lit(i,1) for i in walls[s][j]])
        sg={}
        for i in np.flatnonzero(np.any(A,axis=1)):
            v=primitive(tuple(map(int,A[i])))
            sg.setdefault(v,[]).append(lit(i,1))
        N=list(sg)
        pos=[]
        for group in sg.values():
            if len(group)==1: pos.append(group[0]); continue
            f=self.new()
            for l in group: self.add([-sel,-f,l])
            self.add([-sel,f]+[-l for l in group])
            pos.append(f)
        ids={v:i for i,v in enumerate(N)}
        for i,v in enumerate(N):
            j=ids.get(tuple(-x for x in v),-1)
            if j>i: self.add([-sel,pos[i],pos[j]])
        Y,Z=demand_vectors(A,B,1)
        for dem,z in zip(Y[:64],Z[:64]): self.move(record(dem,z))
        rad=1
        for it in range(150):
            self.sol.conf_budget(18000)
            ok=self.sol.solve_limited(assumptions=ass)
            if ok is False: return "excluded"
            if ok is None: return "solver budget"
            model=self.sol.get_model()
            val=np.array(model[:168])>0
            assert np.array_equal(np.abs(model[:168]),np.arange(1,169))
            s=val[:84].astype(np.int64)+val[84:168]
            while True:
                available=np.flatnonzero((Y<=s).all(axis=1))
                if len(available)>=3:
                    fresh=0
                    for k in available[:16]:
                        key=record(Y[k],Z[k])
                        if key not in self.installed:
                            self.move(key)
                            fresh+=1
                    assert fresh
                    diag["move refinements"]+=1
                    break
                m=dependence(N,[i for i,f in enumerate(pos) if model[f-1]<0])
                if m>0:
                    self.add([-sel]+[pos[i] for i in bits(m)])
                    diag["dimension refinements"]+=1
                    break
                if rad==2: return "relaxation survives" if m==0 else "FM budget"
                rad=2
                Y,Z=demand_vectors(A,B,2)
                diag["radius-two expansions"]+=1
        return "iteration budget"

start=monotonic()
for d in (5,6):
    pats=[p for p in combinations_with_replacement(range(128),3) if
          sum(C[i] for i in p)==21-d and p<=tuple(sorted(rev[i] for i in p))]
    stats=Counter()
    diag=Counter()
    rem=[]
    sh=Shard()
    last=None
    for no,p in enumerate(pats):
        if monotonic()-start>258: break
        if no and no%192==0:
            sh.sol.delete()
            sh=Shard()
        last=p
        qs=[p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
        gs=[(q,close(q)) for q in qs]
        gs=[(q,u,*geom(u)) for q,u in gs]
        gaps=sum(m.bit_count() for m in p)
        if any(proj<gaps for q,u,A,B,proj in gs):
            stats["deficient projection"]+=1
        else:
            status="no target-dimensional upper space"
            for q,u,A,B,proj in gs:
                if A.shape[1]!=d: continue
                status=sh.check(q,u,A,B)
                if status=="excluded": break
            stats[status]+=1
            if status!="excluded": rem.append(p)
        if (no+1)%2000==0:
            print("dimension",d,"prefix",no+1,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    sh.sol.delete()
    print("Dimension",d,"stratum",len(pats),"processed",sum(stats.values()),"last",last,
          "counts",dict(stats),"first residuals",rem[:20],"refinements",dict(diag),
          "distinct certified physical moves",len(phys),flush=True)
    if monotonic()-start>258: break
```

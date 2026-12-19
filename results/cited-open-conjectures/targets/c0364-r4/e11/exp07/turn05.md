```python
import ctypes as ct
import ctypes.util
import itertools as it
import re
from functools import lru_cache
import numpy as np

P = [(i,j) for i in range(9) for j in range(9-i)]
ix = {p:k for k,p in enumerate(P)}
E = np.eye(45,dtype=int)
sites = [(2,2),(3,2),(2,3),(3,3)]
R = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for x,y in P:
        p=(x+a[0],y+a[1]); q=(x+b[0],y+b[1])
        s=(p[0]+b[0],p[1]+b[1])
        if {p,q,s} <= ix.keys():
            R.append(E[ix[p]]+E[ix[q]]-E[ix[x,y]]-E[ix[s]])
R = np.array(R)
free = [p for p in P if p not in [(0,0),(8,0),(0,8)]]
L = np.zeros((45,42),dtype=int)
for j,p in enumerate(free): L[ix[p],j]=1
L[ix[8,0]]=L[ix[7,0]]
L[ix[0,8]]=L[ix[1,7]]
B=R@L
S=R[:,[ix[p] for p in sites]]
edges=[np.diff(E[[ix[p] for p in path]],axis=0)@L for path in
       ([(i,0) for i in range(9)],[(8-j,j) for j in range(9)],[(0,j) for j in range(9)])]

def joint(m,sign):
    A=[]
    for j in range(4):
        T=np.zeros((84,55),dtype=int); T[:,:42]=(m if j==3 else 1)*B
        if j: T[:,42+4*(j-1):42+4*j]=S
        A.extend(T)
    for ed in edges:
        for row in np.vstack((ed[:-1]-ed[1:],ed[-1:])):
            A.append(np.r_[row,np.zeros(13,dtype=int)])
    U=np.zeros((3,4,55),dtype=int)
    U[1,:,42:46]=np.eye(4,dtype=int)
    U[2,:,46:50]=np.eye(4,dtype=int)
    W=np.zeros((4,55),dtype=int); W[:,50:54]=np.eye(4,dtype=int)
    g=sign*np.array([0,0,1,-1])
    t=np.zeros(55,dtype=int); t[-1]=1
    for i,f in enumerate(np.array([[1,0,0,0],[0,1,0,0],[-1,-1,0,0]])):
        for j in range(3):
            if j!=i: A.append(f@(U[i]-U[j])-t)
        A.append(g@(W-m*U[i])-t)
    A.append(t)
    A=np.unique(A,axis=0)
    return A[np.any(A,axis=1)]

lib=ct.CDLL(ctypes.util.find_library("z3"))
def sig(k,r,*args):
    f=getattr(lib,k); f.argtypes=list(args); f.restype=r
    return f
ptr=ct.c_void_p; cs=ct.c_char_p
mkcfg=sig("Z3_mk_config",ptr)
delcfg=sig("Z3_del_config",None,ptr)
mkctx=sig("Z3_mk_context",ptr,ptr)
delctx=sig("Z3_del_context",None,ptr)
ev=sig("Z3_eval_smtlib2_string",cs,ptr,cs)
names=[f"x{i}" for i in range(55)]
def lit(a):
    return str(int(a)) if a>=0 else f"(- {-int(a)})"
def lin(row):
    v=[n if a==1 else f"(- {n})" if a==-1 else f"(* {lit(a)} {n})" for n,a in zip(names,row) if a]
    return "0" if not v else v[0] if len(v)==1 else "(+ "+" ".join(v)+")"
def solve(assertions):
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    def run(text): return ev(ctx,text.encode()).decode().strip()
    try:
        stmt=(["(set-option :timeout 10000)","(set-logic QF_LIA)"]+
              [f"(declare-const {n} Int)" for n in names]+
              [f"(assert {a})" for a in assertions]+["(check-sat)"])
        res=run("\n".join(stmt))
        if res!="sat": return res,None
        val=run("(get-value ("+" ".join(names)+"))")
        matches=re.findall(r"\((x\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",val)
        d={k:-int(a) if a else int(b) for k,a,b in matches}
        return res,np.array([d[k] for k in names])
    finally:
        delctx(ctx)

# Count literal skew LR tableaux by reading cells right-to-left and top-down.
# Processing one row at a time lets the cache forget earlier rows.
@lru_cache(None)
def lr(b):
    lam,mu,nu=b
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)): return 0
    @lru_cache(None)
    def rows(i,used,above):
        if i==len(nu): return int(used==mu)
        row=[]
        cnt=list(used)
        def fill(j):
            if j<=lam[i]: return rows(i+1,tuple(cnt),tuple(reversed(row)))
            lo=1
            if i and lam[i-1]<j<=nu[i-1]: lo=1+above[j-lam[i-1]-1]
            hi=row[-1] if row else min(i+1,len(mu))
            ans=0
            for v in range(lo,hi+1):
                k=v-1
                if cnt[k]>=mu[k] or (k and cnt[k]>=cnt[k-1]): continue
                cnt[k]+=1; row.append(v)
                ans+=fill(j-1)
                row.pop(); cnt[k]-=1
            return ans
        return fill(nu[i])
    return rows(0,(0,)*len(mu),())

def pad(x): return tuple(x)+(0,)*(8-len(x))
data=[
    (2,1,((4,4,3,2,1),(4,4,3,2),(6,6,5,4,4,2)),((-1,1,0,0),(-1,0,-1,0),(0,1,1,0))),
    (2,-1,((4,4,3,2),(5,4,2,1),(6,6,4,4,3,2)),((-1,1,0,0),(-1,0,0,0),(-2,0,-2,0))),
    (3,1,((4,4,3,1),(6,4,3,2),(6,6,5,4,4,2)),((-1,1,0,0),(-1,0,-1,0),(0,1,1,0))),
    (3,-1,((4,4,3,1),(6,4,2,1),(6,6,4,4,3,2)),((-1,1,0,0),(-1,0,0,0),(-3,0,-3,0)))]
for m,sign,parts,offsets in data:
    b=tuple(map(pad,parts)); A=joint(m,sign); forms=list(map(lin,A))
    constraints=[f"(>= {z} 0)" for z in forms]+["(= x54 1)"]
    constraints += [f"(= {lin(row)} {lit(k)})" for ed,part in zip(edges,b) for row,k in zip(ed,part)]
    constraints += [f"(= {n} {lit(k)})" for n,k in zip(names[42:54],it.chain(*offsets))]
    result,x=solve(constraints)
    assert result=="sat" and min(A@x)>=0 and x[-1]==1
    steps=0
    while True:
        # Exact Hilbert irreducibility test: at t=1 a proper split
        # necessarily has a nonzero t=0 summand y and 0 <= A*y <= A*x.
        constraints=["(= x54 0)","(or "+" ".join(f"(distinct {n} 0)" for n in names[:-1])+")"]
        for z,k in zip(forms,A@x):
            constraints.append(f"(= {z} 0)" if k==0 else f"(and (>= {z} 0) (<= {z} {k}))")
        result,y=solve(constraints)
        if result!="sat": break
        assert np.any(y) and y[-1]==0 and min(A@y)>=0 and min(A@(x-y))>=0
        x-=y; steps+=1
    b=tuple(tuple(map(int,ed@x[:42])) for ed in edges)
    scaled=tuple(tuple(m*a for a in part) for part in b)
    h=L@x[:42]
    print("scale/sign",m,sign,"split test",result,"subtractions",steps,"boundary",b,
          "exact (H(1),H(m))",(lr(b),lr(scaled)),"u,v,w",x[42:54].reshape(3,4).tolist(),
          "anchor rows",[[int(h[ix[i,j]]) for j in range(9-i)] for i in range(9)],flush=True)
```

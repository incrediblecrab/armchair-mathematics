```python
from itertools import product
from functools import reduce
from operator import and_, or_
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start=monotonic()
c=(4,3,3,3,2)
def box(b): return product(*(range(v+1) for v in b))
P=list(box(c)); N=len(P); idx={x:i for i,x in enumerate(P)}
X=np.array(P); ALL=(1<<N)-1
def mask(ids): return sum(1<<int(i) for i in ids)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def vec(m):
    return np.unpackbits(np.frombuffer(m.to_bytes(N//8,"little"),dtype=np.uint8),
                         bitorder="little").astype(np.int64)
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def coeff(s,x): return prod(C(a-2*q,k-q) for a,q,k in zip(c,s,x))
W=np.array([coeff((0,)*5,x) for x in P],dtype=np.int64)
comp=[mask(np.flatnonzero(np.all(X>=x,axis=1)|np.all(X<=x,axis=1))) for x in X]
S=[s for s in box(tuple(a//2 for a in c)) if 2<=sum(s)<=5]
V=np.array([[coeff(s,x) for x in P] for s in S],dtype=np.int64)
B=np.array([comb(15-2*sum(s),6-sum(s)) for s in S],dtype=np.int64)
I=[{(l,h):mask(np.flatnonzero((X[:,j]>=l)&(X[:,j]<=h)))
    for l in range(a+1) for h in range(l,a+1)} for j,a in enumerate(c)]
probes=[p for p in P if sum(p)==7]
TR=[[reduce(and_,(J[v,v+a-b] for J,v,a,b in zip(I,t,c,p))) for t in box(p)]
    for p in probes]
def center(s):
    rem=tuple(a-2*q for a,q in zip(c,s))
    R=reduce(and_,(J[q,a-q] for J,q,a in zip(I,s,c)))
    pairs=[p for p in box(rem) if sum(p)==2]
    targets=[(1<<prod(b+1 for b in p))-1 for p in pairs]
    hits={i:[sum(1<<j for j,t in enumerate(box(p))
                 if all(0<=x-q-b<=h-g for x,q,b,h,g in zip(P[i],s,t,rem,p)))
             for p in pairs] for i in bits(R)}
    opts=[]
    def visit(av,f,m,w):
        opts.append(f)
        while av:
            b=av&-av; av-=b; i=b.bit_length()-1
            g=[v|h for v,h in zip(m,hits[i])]
            ww=w+coeff(s,P[i])
            if ww<=5 and all(v!=h for v,h in zip(g,targets)):
                visit(av&~comp[i],f|b,g,ww)
    visit(R,0,[0]*len(pairs),0)
    return R,[f for f in opts if not any(f!=g and (f&g)==f for g in opts)]
centers={s:center(s) for s in S if sum(s)==5}
central=centers[(1,1,1,1,1)][0]

rr=[]; cc=[]; dd=[]; rhs=[]
def row(terms,b):
    j=len(rhs); rhs.append(b)
    for k,v in terms: rr.append(j); cc.append(k); dd.append(v)
for i,x in enumerate(P):
    pred=[idx[x[:j]+(v-1,)+x[j+1:]] for j,v in enumerate(x) if v]
    for h in pred or [None]:
        row([(i,1),(N+i,-1)]+([] if h is None else [(N+h,1)]),0)
for v,b in zip(V,B):
    row(((int(i),int(v[i])) for i in np.flatnonzero(v)),int(b))
nvar=2*N
for R,opts in centers.values():
    cols=list(range(nvar,nvar+len(opts))); nvar+=len(opts)
    row([(j,1) for j in cols],1)
    for i in bits(R):
        row([(i,1)]+[(j,-1) for j,g in zip(cols,opts) if (g>>i)&1],0)
A=sparse.csr_matrix((dd,(rr,cc)),shape=(len(rhs),nvar),dtype=np.int64)
rhs=np.array(rhs,dtype=np.int64)
obj=np.zeros(nvar,dtype=np.int64); obj[:N]=W
D=10**6
def bound(f,av):
    lo=np.zeros(nvar,dtype=np.int64); hi=np.ones(nvar,dtype=np.int64)
    lo[:N]=vec(f); hi[:N]=vec(av)
    res=linprog(-obj,A_ub=A,b_ub=rhs,bounds=np.column_stack((lo,hi)),method="highs")
    assert res.success,res.message
    lam=np.maximum(0,np.rint(-res.ineqlin.marginals*D)).astype(np.int64)
    assert int(lam.max())<10**11
    red=D*obj-A.T@lam
    num=int(lam@rhs+np.maximum(red,0)@hi+np.minimum(red,0)@lo)
    return num,red[:N],res.x[:N]

def certificate(sup):
    w=sum(int(W[i]) for i in bits(sup))
    if w<5006 or any((comp[i]&sup)!=(1<<i) for i in bits(sup)): return
    miss=[]
    for p,T in zip(probes,TR):
        t=next((t for t,h in zip(box(p),T) if not h&sup),None)
        if t is None: return
        miss.append((p,t))
    print("COUNTEREXAMPLE",w,"profiles",[P[i] for i in bits(sup)],"missing",miss,flush=True)
    raise SystemExit

def solve(ids):
    root=mask(ids)
    av0=(ALL&~(central|reduce(or_,(comp[i] for i in ids),0)))|root
    stack=[(root,av0,0)]
    stats=Counter(); first=None; bestclosed=-1; depthmax=0
    while stack and monotonic()-start<245:
        f,av,depth=stack.pop()
        depthmax=max(depthmax,depth)
        if any((f&R) and not any((f&R)&~g==0 for g in opts)
               for R,opts in centers.values()) or np.any(V@vec(f)>B):
            stats["incompatible fixed selection"]+=1; continue
        num,red,z=bound(f,av); stats["LP"]+=1
        if num<5006*D:
            stats["LP closed"]+=1
            bestclosed=max(bestclosed,num//D); continue
        sup=mask(np.flatnonzero(z>1e-8))
        certificate(sup)
        # Excluding h also removes its positive reduced-cost contribution
        # from this node's exact dual upper bound.
        dualpos=mask(np.flatnonzero(red>0)) & av
        bestkey=None; bestkids=None; bestp=None; totalchoices=None
        for pi,T in enumerate(TR):
            if not all(h&sup for h in T): continue
            opts=sorted({av&h for h in T if not h&f},key=int.bit_count)
            minimal=[]
            for h in opts:
                if not any((h&q)==q for q in minimal): minimal.append(h)
            kids=[]; costs=[]
            for h in minimal:
                if num-sum(int(red[i]) for i in bits(h&dualpos))<5006*D: continue
                kids.append(h)
                costs.append(sum(int(W[i])*float(z[i]) for i in bits(h&sup)))
            key=(len(kids),-min(costs,default=0),-sum(costs))
            if bestkey is None or key<bestkey:
                bestkey=key; bestkids=kids; bestp=pi; totalchoices=len(minimal)
                if not kids: break
        if bestkids is not None:
            stats["trace branches"]+=1
            stats["children closed by parent dual"]+=totalchoices-len(bestkids)
            if first is None: first=(num//D,probes[bestp],totalchoices,len(bestkids))
            for h in bestkids: stack.append((f,av&~h,depth+1))
        else:
            frac=np.flatnonzero((z>1e-8)&(z<1-1e-8))
            assert len(frac),(num/D,float(W@z))
            i=int(max(frac,key=lambda j:W[j]*min(z[j],1-z[j])))
            assert (av>>i)&1 and not (f>>i)&1
            b=1<<i
            stack.extend([(f,av&~b,depth+1),(f|b,(av&~comp[i])|b,depth+1)])
            stats["binary branches"]+=1
        if stats["LP"]%500==0:
            print("progress",ids,stats["LP"],"pending",len(stack),flush=True)
    print("root",ids,[P[i] for i in ids],"first (bound,probe,minimal exclusions,children)",first,
          "counts",dict(stats),"max depth",depthmax,"largest closed LP floor",bestclosed,
          "pending",len(stack),"seconds",round(monotonic()-start,2),flush=True)
for ids in ([271,307,316],[271,307,448]): solve(ids)
```

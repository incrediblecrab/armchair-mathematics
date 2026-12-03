```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
from itertools import combinations
from fractions import Fraction as F
from collections import Counter, deque
from math import lcm, gcd
from functools import reduce
import time
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr

start = time.monotonic()
def edge(u,v): return (min(u,v),max(u,v))
core = sorted({edge(i,(i+1)%6) for i in range(6)} |
              {edge(i,p) for i in range(6) for p in (6,7)})
mid = {e:i+8 for i,e in enumerate(core)}
edges = {edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        f = (p,i,(i+1)%6)
        edges.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(f,2)),2))
E = sorted(edges)
masks = """1929cde44d0d979cad 41e85094e6c9ea7da7 18d689f44599aca79e
1929c9f44d0d979cad 1ad619f44591aca79e 18d699f44591aca79e
149d312a6cf4acaea7 149d313a6cd4acaea7 1929f1764d0d979ca9
4a7c74399a4a79caa9 19a1f1764d0d979ca9""".split()

def graph_data(m):
    adj = [0]*26
    miss = []
    for i,(u,v) in enumerate(E):
        if m>>i&1:
            adj[u] |= 1<<v; adj[v] |= 1<<u
        else:
            miss.append(i)
    I = []
    def visit(t,p):
        I.append(t)
        while p:
            b = p&-p; p ^= b
            visit(t|b,p&~adj[b.bit_length()-1])
    visit(0,(1<<26)-1)
    raw = np.array(I,dtype=np.int64)
    D = ((raw[:,None]>>np.arange(26))&1).astype(np.int8)
    sizes = D.sum(axis=1)
    assert sizes.max()==11
    u,v = np.array([E[i] for i in miss]).T
    D = np.ascontiguousarray(np.column_stack((D,D[:,u]*D[:,v])))
    safe=[]; paired=[]
    for j,i in enumerate(miss):
        u,v=E[i]
        lower = bool(adj[u]&adj[v])
        if not lower: safe.append((j,3))
        paired.extend((j,l) for l in ((2,5) if lower else (4,3)))
    initial = np.flatnonzero((sizes<=1)|(sizes>=10))
    return raw,D,D.astype(float),miss,safe,paired,initial

def odd_girth(m,miss,paths):
    adj=[[] for _ in range(26)]
    def join(u,v):
        adj[u].append(v); adj[v].append(u)
    for i,(u,v) in enumerate(E):
        if m>>i&1: join(u,v)
    for j,l in paths:
        u,v=E[miss[j]]
        for _ in range(l-1):
            t=len(adj); adj.append([]); join(u,t); u=t
        join(u,v)
    best=10**9
    for v in range(len(adj)):
        q=deque([2*v]); d={2*v:0}
        while q:
            x=q.popleft()
            if d[x]+1>=best: continue
            for z in adj[x//2]:
                y=2*z+1-(x&1)
                if y in d: continue
                d[y]=d[x]+1
                if y==2*v+1:
                    best=d[y]; q.clear(); break
                q.append(y)
    return len(adj),best

def exact_primal(H,h,J,jrhs,r):
    # Evaluate the basic solution exactly, recovering its common denominator
    # by an integer linear solve if individual continued fractions do not agree.
    supp=np.flatnonzero(r.x>1e-10)
    He=H[:,supp].astype(np.int64)
    Je=J[:,supp].astype(np.int64)
    def verify(z):
        den=lcm(*(x.denominator for x in z))
        v=np.array([int(x*den) for x in z],dtype=object)
        return (min(v)>=0 and (He@v==h.astype(object)*den).all()
                and (Je@v<=jrhs.astype(object)*den).all())
    z=[F(float(r.x[t])).limit_denominator(1000000) for t in supp]
    if not verify(z):
        import sympy as sp
        tight=np.abs(r.ineqlin.residual)<1e-8
        M=np.vstack((He,Je[tight])); b=np.r_[h,jrhs[tight]]
        pivot=qr(M.T.astype(float),pivoting=True,mode="economic")[2][:len(supp)]
        mat=sp.Matrix(M[pivot].tolist()); rhs=sp.Matrix(b[pivot].tolist())
        sol=mat.inv(method="DM")*rhs
        z=[F(int(x.p),int(x.q)) for x in sol]
        assert verify(z)
    assert supp[-1]==len(r.x)-1
    return z[-1],len(z)-1,lcm(*(x.denominator for x in z))

def optimum(m,raw,D,B,miss,paths,initial):
    # Variables are weights of independent terminal subsets and delta=r-2.
    # A length 2s path requires overlap >=1-s*delta; length 2s+1
    # requires overlap <=s*delta. These are sufficient by successive
    # two-edge moves, each replacing at most delta units of a vertex palette.
    n=len(miss)
    cols=np.unique(initial)
    j=np.array([x for x,l in paths],dtype=int)
    ls=np.array([l for x,l in paths],dtype=int)
    sg=np.where(ls%2==1,1,-1)
    h=np.array([2]+[1]*26)
    jrhs=np.where(sg==1,0,-1)
    for iteration in range(250):
        sub=D[cols]
        H=np.zeros((27,len(cols)+1),dtype=np.int8)
        H[0,:-1]=1; H[0,-1]=-1
        H[1:,:-1]=sub[:,:26].T
        J=np.empty((len(j),len(cols)+1),dtype=np.int8)
        J[:,:-1]=sg[:,None]*sub[:,26+j].T
        J[:,-1]=-(ls//2)
        c=np.zeros(len(cols)+1); c[-1]=1
        r=linprog(c,A_eq=H,b_eq=h,A_ub=J,b_ub=jrhs,method="highs-ds")
        assert r.success,r.message
        y=r.eqlin.marginals; z=r.ineqlin.marginals
        coeff=np.r_[y[1:],np.bincount(j,weights=z*sg,minlength=n)]
        price=B@coeff+y[0]
        if price.max()<2e-8: break
        price[cols]=-np.inf
        good=np.flatnonzero(price>1e-8)
        assert len(good)
        if len(good)>48:
            good=good[np.argpartition(price[good],-48)[-48:]]
        cols=np.union1d(cols,good)
    else: raise RuntimeError("pricing did not converge")
    delta,nsupp,den=exact_primal(H,h,J,jrhs,r)
    ratio=2+delta

    # Convert the compressed dual into full-graph vertex weights. On an odd
    # path its internals have uniform weight p and optimum p*(s-uv); on an
    # even path the optimum is p*(s-u-v+uv). Every independent terminal
    # subset, including nonmaximal ones, is evaluated below.
    rat=lambda t:F(float(t)).limit_denominator(1000000)
    w=list(map(rat,y[1:]))
    pathw=list(map(rat,-z))
    for (x,l),p in zip(paths,pathw):
        if l%2==0:
            u,v=E[miss[x]]; w[u]+=p; w[v]+=p
    mult=lcm(*(t.denominator for t in w+pathw))
    W=[int(t*mult) for t in w]; P=[int(t*mult) for t in pathw]
    div=reduce(gcd,W+P)
    W=[x//div for x in W]; P=[x//div for x in P]
    assert min(W+P)>=0
    const=0; a=W[:]; b=[0]*n
    for (x,l),p in zip(paths,P):
        const+=(l//2)*p
        if l%2:
            b[x]-=p
        else:
            u,v=E[miss[x]]; a[u]-=p; a[v]-=p; b[x]+=p
    typ=np.int64 if sum(map(abs,a+b))+const<2**62 else object
    scores=const+D@np.array(a+b,dtype=typ)
    alpha=int(max(scores))
    total=sum(W)+sum((l-1)*p for (x,l),p in zip(paths,P))
    assert F(total,alpha)==ratio,(total,alpha,ratio)
    active=cols[np.flatnonzero(r.x[:-1]>1e-10)]
    cert=(W,[(miss[x],l,p) for (x,l),p in zip(paths,P) if p],
          total,alpha,hex(int(raw[np.argmax(scores)])),len(raw),nsupp,den)
    return ratio,cert,active

hist=Counter()
best={}
for text in masks:
    if time.monotonic()-start>250: break
    m=int(text,16)
    raw,D,B,miss,safe,paired,init=graph_data(m)
    for mode,paths in (("safe3",safe),("paired",paired)):
        nv,g=odd_girth(m,miss,paths)
        assert g>=7
        r,cert,active=optimum(m,raw,D,B,miss,paths,init)
        init=np.union1d(init,active)
        hist[(mode,str(r))]+=1
        if mode not in best or r>best[mode][0]:
            best[mode]=(r,text,cert)
            print("record",mode,text,str(r),"terminal_weights",cert[0],
                  "nonzero_paths_(edge_index,length,internal_weight)",cert[1],flush=True)
        print(text,mode,"n,g",nv,g,"exact_chi",str(r),"W,alpha",cert[2:4],
              "maximizing_terminal_mask",cert[4],"subsets,primal_support,primal_scale",cert[5:],
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("histogram",dict(hist),flush=True)
```

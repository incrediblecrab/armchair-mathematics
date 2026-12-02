```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import time, tempfile
from itertools import combinations as C, permutations, product
from math import comb
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import sympy as S

start = time.monotonic()
cache = "/tmp/k4free_flag8_w5v6r01b"
if not os.path.isfile(os.path.join(cache, "tables.npz")):
    cache = tempfile.mkdtemp(prefix="k4free_flag8_")
    print("rebuilding tables in", cache, flush=True)
    def canon(g):
        def rec(P):
            while True:
                ms = [sum(1<<j for j in c) for c in P]
                Q = []
                for c in P:
                    b = {}
                    for i in c:
                        b.setdefault(tuple((g[i]&m).bit_count() for m in ms), []).append(i)
                    Q.extend(b[k] for k in sorted(b))
                if len(P)==len(Q): break
                P=Q
            for j,c in enumerate(P):
                if len(c)<2: continue
                reps=[]
                for x in c:
                    if all((g[x]^g[z]) & ~((1<<x)|(1<<z)) for z in reps): reps.append(x)
                if len(reps)>1:
                    return min(rec(P[:j]+[[x],[z for z in c if z!=x]]+P[j+1:]) for x in reps)
            p=sum(P,[])
            return tuple(sum(((g[i]>>z)&1)<<j for j,z in enumerate(p)) for i in p)
        return rec([list(range(len(g)))])
    gs=[(0,)]
    for n in range(1,8):
        out=set()
        for g in gs:
            ts=[sum(1<<i for i in c) for c in C(range(n),3)
                if all(g[i]>>j&1 for i,j in C(c,2))]
            for m in range(1<<n):
                if not any(t&m==t for t in ts):
                    out.add(canon(tuple(q+(((m>>i)&1)<<n) for i,q in enumerate(g))+(m,)))
        gs=sorted(out)
    edges=list(C(range(8),2)); ix={e:i for i,e in enumerate(edges)}
    def pos(i,j): return ix[min(i,j),max(i,j)]
    A=np.array([sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(edges)) for g in gs],np.uint32)
    counts=np.zeros((len(gs),9),np.int32); tot=np.ones(9,np.int64)
    for k in range(2,9):
        mm=[]
        for c in C(range(8),k):
            if k==2: mm.append(1<<pos(*c)); continue
            for tail in permutations(c[1:]):
                if tail[0]>tail[-1]: continue
                h=(c[0],)+tail
                mm.append(sum(1<<pos(h[j-1],h[j]) for j in range(k)))
        M=np.array(mm,np.uint32); tot[k]=len(M)
        for j in range(0,len(gs),128):
            counts[j:j+128,k]=((A[j:j+128,None]&M)==M).sum(axis=1)
    mom=counts*(3**np.arange(9)/tot)
    def B(j): return mom[:,j+2]+2*mom[:,j+3]+mom[:,j+4]
    R=np.column_stack([4-B(0)/9]+[2*B(j)-B(j+1) for j in range(4)])
    e5=list(C(range(5),2)); i5={e:i for i,e in enumerate(e5)}
    bad=[sum(1<<i5[e] for e in C(c,2)) for c in C(range(5),4)]
    def rel(m,p):
        return sum(((m>>i5[tuple(sorted((p[x],p[z])))])&1)<<i for i,(x,z) in enumerate(e5))
    cm=[min(rel(m,(0,1)+p) for p in permutations((2,3,4))) if not any(m&t==t for t in bad)
        else -1 for m in range(1024)]
    flags=sorted(set(cm)-{-1},key=lambda m:(m&1,m))
    fi={m:i for i,m in enumerate(flags)}; lu=np.array([fi.get(m,-1) for m in cm])
    nf=len(flags); split=sum(not(m&1) for m in flags)
    cc=[]
    for x,z in permutations(range(8),2):
        rem=set(range(8))-{x,z}; V={}
        for t in C(sorted(rem),3):
            p=(x,z)+t
            V[t]=lu[sum((((A>>pos(p[i],p[j]))&1)<<k) for k,(i,j) in enumerate(e5))]
        cc.extend((v*nf+V[tuple(sorted(rem-set(t)))]).astype(np.int32) for t,v in V.items())
    code=np.array(cc).T.copy(); den=code.shape[1]
    P=sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                         np.arange(len(gs)+1,dtype=np.int32)*den),shape=(len(gs),nf*nf))
    P.sum_duplicates(); del cc,code
    v=np.zeros(nf,np.int32)
    for b in (0,1):
        for ex in product(range(3),repeat=3):
            c=(0,b)+ex
            v[lu[sum(int(c[i]!=c[j])<<k for k,(i,j) in enumerate(e5))]]+=1
    y,t=S.symbols("y t")
    H=[(1+y)**2/9]+[(1+y)**2*(y-2)*y**j for j in range(4)]
    T=[]
    for neg,lo,hi in [(True,S.Rational(-3,2),0),(False,0,2)]:
        G=[S.cancel(h/(1+y)**2 if neg else (h-int(i==0))/(2-y)) for i,h in enumerate(H)]
        d=max(int(S.degree(g,y)) for g in G)
        for j in range(8):
            l=lo+S.Rational(j,8)*(hi-lo); r=lo+S.Rational(j+1,8)*(hi-lo)
            cols=[]
            for g in G:
                pp=S.Poly(g.subs(y,l+(r-l)*t),t)
                cols.append([sum(pp.nth(h)*S.Rational(comb(i,h),comb(d,h)) for h in range(i+1))
                             for i in range(d+1)])
            T.extend(zip(*cols))
    T=np.array(T,float); T/=np.maximum(np.abs(T).max(axis=1),1)[:,None]
    sparse.save_npz(os.path.join(cache,"P.npz"),P)
    np.savez(os.path.join(cache,"tables.npz"),A=A,counts=counts,tot=tot,R=R,T=T,v=v,
             flags=flags,split=split,den=den)
else:
    P=sparse.load_npz(os.path.join(cache,"P.npz"))
    with np.load(os.path.join(cache,"tables.npz")) as tab:
        A,R,T,v,flags=(tab[k] for k in ("A","R","T","v","flags"))
        den,split=int(tab["den"]),int(tab["split"])

ng,nf=len(A),len(v)
edges=list(C(range(8),2))
def multipartite(m):
    adj=[0]*8
    for k,(i,j) in enumerate(edges):
        if m>>k&1: adj[i]|=1<<j; adj[j]|=1<<i
    return all((adj[i]>>j)&1 or adj[i]==adj[j] for i,j in edges)
tight=np.array([multipartite(int(m)) for m in A])
assert ng==6431 and den==1120 and v[:split].sum()==v[split:].sum()==27
print("tables ready",cache,"mandatory tight graphs",tight.sum(),flush=True)

# Work on a restricted set of graph rows and add violated rows AND integer
# flag squares. Keep a positive buffer on all rows not forced to be tight.
eta=1/10000
target=R[:,0]-eta*(~tight)
Ttarget=T[:,0]-1e-5
dirs=[]; scales=[]; cols=np.empty((ng,0)); observed=set()
def column(f):
    g=tuple(f)
    if g in observed or tuple(-f) in observed: return None
    observed.add(g)
    q=P@np.outer(f,f).ravel()
    m=int(np.max(np.abs(q)))
    if not m: return None
    assert int(f@v)==0
    dirs.append(f.copy()); scales.append(m)
    return q/m
W=np.flatnonzero(tight)
mu=np.zeros(ng)
for it in range(220):
    nc=cols.shape[1]
    lp=linprog([0]*4+[1]+[0]*nc,
        A_ub=np.vstack((np.c_[-R[W,1:],-np.ones(len(W)),cols[W]],
                        np.c_[-T[:,1:],np.zeros((len(T),nc+1))])),
        b_ub=np.r_[target[W],Ttarget],bounds=[(None,None)]*4+[(0,None)]*(1+nc),
        method="highs-ds",options={"dual_feasibility_tolerance":1e-8,
                                   "primal_feasibility_tolerance":1e-8})
    assert lp.success,lp.message
    a,delta,x=lp.x[:4],lp.x[4],lp.x[5:]
    slack=target+R[:,1:]@a+delta-cols@x
    if it%5==0 or (delta<1e-8 and slack.min()>-1e-7):
        print("it",it,"rows",len(W),"columns",nc,"delta",round(delta,9),
              "worst missing row",round(slack.min(),8),"seconds",round(time.monotonic()-start,1),flush=True)
    if delta<1e-8 and slack.min()>-1e-7:
        print("numerical feasibility with buffer; parameters",a,"positive weights",sum(x>1e-10),flush=True)
        break
    if time.monotonic()-start>240: break
    mu[:]=0; mu[W]=-lp.ineqlin.marginals[:len(W)]
    act=W[(mu[W]>1e-9)|(slack[W]<5e-6)|tight[W]]
    # Always retain tight rows. Pruning keeps the simplex solve small.
    if len(W)>750: W=np.union1d(act,np.argsort(slack)[:180])
    viol=np.flatnonzero(slack < -2e-8)
    if len(viol):
        W=np.union1d(W,viol[np.argsort(slack[viol])[:55]])
    more=[]
    if delta>1e-8 or not len(viol):
        D=np.asarray(P.T@mu).reshape(nf,nf)/den
        for sl in (slice(0,split),slice(split,nf)):
            w=v[sl].astype(np.int64)
            proj=np.eye(len(w))-np.outer(w,w)/(w@w)
            M=proj@D[sl,sl]@proj
            vals,Z=np.linalg.eigh((M+M.T)/2)
            unit=np.flatnonzero(w==1)
            assert len(unit)
            for j in range(min(9,len(vals))):
                if vals[j]>-3e-9: break
                u=np.rint(3000*(proj@Z[:,j])).astype(np.int64)
                u[unit[0]]-=u@w
                f=np.zeros(nf,np.int64); f[sl]=u
                c=column(f)
                if c is not None: more.append(c)
        if more: cols=np.column_stack([cols]+more)
    if not more and not len(viol):
        print("no improving square",flush=True); break
    if cols.shape[1]>280:
        keep=np.r_[np.flatnonzero(x>1e-10),np.arange(max(0,nc-55),cols.shape[1])]
        keep=np.unique(keep)
        cols=cols[:,keep]; dirs=[dirs[i] for i in keep]; scales=[scales[i] for i in keep]
else:
    print("iteration cap")
if len(x)==len(dirs):
    keep=np.flatnonzero(x>1e-11)
    np.savez(os.path.join(cache,"solution.npz"),dirs=np.array([dirs[i] for i in keep]),
             scales=np.array([scales[i] for i in keep]),x=x[keep],a=a,delta=delta)
    print("saved restricted solution",cache,"delta",delta,"minimum row slack",slack.min(),flush=True)
```

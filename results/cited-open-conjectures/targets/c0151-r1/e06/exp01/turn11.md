```python
# Can the degree-eight proof be verified with a short list of explicitly
# indexed flag squares instead of 232 dense, solver-generated directions?
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import time
from itertools import combinations as C, permutations, product
from fractions import Fraction as F
from math import lcm
import numpy as np
import networkx as nx
import sympy as S
from scipy import sparse
from scipy.optimize import linprog

start=time.monotonic()
E=list(C(range(8),2)); ix={e:i for i,e in enumerate(E)}
def pos(i,j): return ix[min(i,j),max(i,j)]
def canon(g):
    def rec(P):
        while True:
            ms=[sum(1<<j for j in c) for c in P]; Q=[]
            for c in P:
                b={}
                for i in c:
                    b.setdefault(tuple((g[i]&m).bit_count() for m in ms),[]).append(i)
                Q.extend(b[k] for k in sorted(b))
            if len(Q)==len(P): break
            P=Q
        for j,c in enumerate(P):
            reps=[]
            for x in c:
                if all((g[x]^g[z]) & ~((1<<x)|(1<<z)) for z in reps): reps.append(x)
            if len(reps)>1:
                return min(rec(P[:j]+[[x],[z for z in c if z!=x]]+P[j+1:]) for x in reps)
        p=sum(P,[])
        return tuple(sum(((g[i]>>z)&1)<<j for j,z in enumerate(p)) for i in p)
    return rec([list(range(len(g)))])
gs=set()
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(k)>=4 for k in nx.find_cliques(G)): continue
    g=tuple(sum(1<<j for j in G[i]) for i in range(7))
    tri=[sum(1<<i for i in c) for c in C(range(7),3) if all(g[i]>>j&1 for i,j in C(c,2))]
    for m in range(128):
        if not any(t&m==t for t in tri):
            gs.add(canon(tuple(q+(((m>>i)&1)<<7) for i,q in enumerate(g))+(m,)))
gs=sorted(gs)
A=np.array([sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(E)) for g in gs],np.uint32)
ng=len(gs); assert ng==6431
tight=np.array([all((g[i]>>j)&1 or g[i]==g[j] for i,j in E) for g in gs])
assert tight.sum()==10
fc=[0,0,45,50,-31,-25,16,3,-2]
terms=[]
for k in range(2,9):
    mm=[]
    for c in C(range(8),k):
        if k==2: mm.append(1<<pos(*c)); continue
        for t in permutations(c[1:]):
            if t[0]>t[-1]: continue
            h=(c[0],)+t
            mm.append(sum(1<<pos(h[j-1],h[j]) for j in range(k)))
    M=np.array(mm,np.uint32)
    count=np.concatenate([((a[:,None]&M)==M).sum(axis=1) for a in np.array_split(A,50)])
    terms.append((F(fc[k]*3**k,45*len(M)),count))
L=lcm(*(q.denominator for q,_ in terms))
ri=4*L-sum(int(q*L)*c for q,c in terms)
target=ri/L-1e-4*(~tight)

e5=list(C(range(5),2)); p5={e:i for i,e in enumerate(e5)}
def rel(m,p):
    return sum(((m>>p5[tuple(sorted((p[x],p[z])))])&1)<<i for i,(x,z) in enumerate(e5))
exps=[(0,1)+p for p in permutations((2,3,4))]
orb=[tuple(sorted(set(rel(m,p) for p in exps))) for m in range(1024)]
bad=[sum(1<<p5[e] for e in C(c,2)) for c in C(range(5),4)]
flags=sorted({min(orb[m]) for m in range(1024) if not any(m&t==t for t in bad)},
             key=lambda m:(m&1,m))
fi={m:i for i,m in enumerate(flags)}
lu=np.array([fi.get(min(z),-1) for z in orb]); nf=len(flags)
cc=[]
for x,z in permutations(range(8),2):
    rem=set(range(8))-{x,z}; V={}
    for t in C(sorted(rem),3):
        p=(x,z)+t
        V[t]=lu[sum((((A>>pos(p[i],p[j]))&1)<<k) for k,(i,j) in enumerate(e5))]
    cc.extend((v*nf+V[tuple(sorted(rem-set(t)))]).astype(np.int32) for t,v in V.items())
code=np.array(cc).T.copy()
P=sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                     np.arange(ng+1,dtype=np.int32)*1120),shape=(ng,nf*nf))
P.sum_duplicates(); del cc,code
v=np.zeros(nf,np.int64)
for b in (0,1):
    for ex in product(range(3),repeat=3):
        c=(0,b)+ex
        v[lu[sum(int(c[i]!=c[j])<<k for k,(i,j) in enumerate(e5))]]+=1

# Small dictionaries of rooted subgraph counts. A mask is a non-induced
# monomial averaged over the three free labels. Symmetrize/antisymmetrize
# in the two roots, then subtract its mean on the balanced Turan graph.
def mode(m):
    deg=[sum(bool(m&(1<<k)) for k,e in enumerate(e5) if i in e) for i in range(5)]
    free=sum(d>0 for d in deg[2:])
    path=(sum(d==1 for d in deg)==2 and max(deg)<=2 and
          nx.is_connected(nx.Graph([e for k,e in enumerate(e5) if m&(1<<k)])))
    endpointpath=path and deg[0]==deg[1]==1
    if free<=1 or endpointpath: return 0
    if path: return 1
    if free<=2: return 2
    if m.bit_count()<=4: return 3
    return 4
patterns=[m for m in sorted(set(min(o) for o in orb)) if m and not(m&1)]
modes={m:mode(m) for m in patterns}
flags=np.array(flags)
bases=[]; labels=[]
sw=(1,0,2,3,4)
for b,parity in product((0,1),(1,-1)):
    I=np.flatnonzero(flags%2==b)
    V=[]; lab=[]; orth=[]
    for m in sorted(patterns,key=lambda q:(modes[q],q)):
        s=min(orb[rel(m,sw)])
        if s<m: continue
        def col(m):
            return sum(((flags[I]&z)==z).astype(np.int64) for z in orb[m])
        c=col(m)+parity*col(s)
        c=27*c-(v[I]@c)
        d=np.gcd.reduce(np.abs(c))
        if not d: continue
        c//=d
        u=c.astype(float)
        for q in orth: u-=q*(q@u)
        if np.linalg.norm(u)<1e-7: continue
        orth.append(u/np.linalg.norm(u)); lab.append((modes[m],m))
        V.append(c)
    bases.append((I,np.array(V).T)); labels.append(lab)
print("feature dimensions, cumulative",[[sum(l<=g for l,m in ll) for ll in labels]
                                       for g in range(5)],flush=True)

# Generate squares of single features or pairs with small integer ratios.
# Check every induced graph first, then rationalize the LP if a compact
# certificate is found. Sparse pricing avoids a large master LP.
for stage in range(4):
    if time.monotonic()-start>190: break
    desc=[]; raw=[]; limit=26
    for b,((I,V),ll) in enumerate(zip(bases,labels)):
        ids=[j for j,(g,m) in enumerate(ll) if g<=stage][:limit]
        for j in ids:
            desc.append((b,j,-1,1,0))
            f=np.zeros(nf,np.int64); f[I]=V[:,j]; raw.append(f)
        for j,k in C(ids,2):
            for a,h in [(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]:
                desc.append((b,j,k,a,h)); f=np.zeros(nf,np.int64)
                f[I]=a*V[:,j]+h*V[:,k]; raw.append(f)
    # First precompute pairwise Gram columns, then combine linearly; no
    # large dense matrix of nxn flags times all dictionary directions.
    blockdata=[]
    for b,((I,V),ll) in enumerate(zip(bases,labels)):
        t=min(limit,sum(g<=stage for g,m in ll))
        f=np.zeros((nf,t),np.int64); f[I]=V[:,:t]
        prod={}
        for j in range(t):
            for k in range(j+1):
                prod[j,k]=P@np.outer(f[:,j],f[:,k]).ravel()
        blockdata.append(prod)
    scales=[]; cols=np.empty((ng,len(desc)),np.float32)
    for h,(b,j,k,a,c) in enumerate(desc):
        g=blockdata[b]
        u=a*a*g[j,j]
        if k>=0: u=u+c*c*g[k,k]+2*a*c*g[k,j]
        sc=max(1,int(np.max(abs(u)))); scales.append(sc); cols[:,h]=u/sc
    del blockdata
    print("stage",stage,"indexed squares",len(desc),"elapsed",round(time.monotonic()-start,1),flush=True)
    W=np.flatnonzero(tight); J=np.arange(min(4,len(desc))); solved=False
    for it in range(180):
        B=cols[np.ix_(W,J)].astype(float)
        lp=linprog([1]+[0]*len(J),A_ub=np.c_[-np.ones(len(W)),B],
                   b_ub=target[W],bounds=(0,None),method="highs-ds")
        assert lp.success
        de=lp.x[0]; chosen=lp.x[1:]>1e-10
        active=J[chosen]
        sl=target+de-cols[:,active].astype(float)@lp.x[1:][chosen]
        prices=cols[W].T@(-lp.ineqlin.marginals)
        if de<1e-8 and sl.min()>-4e-7: solved=True; break
        wr=np.flatnonzero(sl < -4e-7)
        cj=np.flatnonzero(prices < -5e-8)
        wn=np.union1d(W,wr[np.argsort(sl[wr])[:45]])
        jn=np.union1d(J,cj[np.argsort(prices[cj])[:35]])
        if np.array_equal(W,wn) and np.array_equal(J,jn): break
        W,J=wn,jn
        if time.monotonic()-start>240: break
    print("  objective",de,"worst",sl.min(),"iterations",it,"active squares",len(active),flush=True)
    if not solved: continue
    Q=np.column_stack([P@np.outer(raw[h],raw[h]).ravel() for h in active])
    M=S.Matrix(Q[tight].tolist()); piv=list(M.rref()[1])
    rhs=S.Matrix([S.Rational(int(z),L) for z in ri[tight]])
    for decimals in (10,14,18,22):
        z=[S.Rational(round(float(x)/scales[h]*10**decimals),10**decimals)
           for x,h in zip(lp.x[1:][chosen],active)]
        corr=M[:,piv].gauss_jordan_solve(rhs-M*S.Matrix(z))[0]
        for j,c in zip(piv,corr): z[j]+=c
        if min(z)<0: continue
        den=lcm(L,*(int(w.q) for w in z))
        residual=ri.astype(object)*(den//L)-Q.astype(object)@np.array([int(w*den) for w in z],object)
        if min(residual)>=0: break
    if min(z)>=0 and min(residual)>=0:
        print("EXACT compressed proof; common denominator",den,
              "min nontight residual",F(int(min(residual[~tight])),den),flush=True)
        for h,w in zip(active,z):
            b,j,k,a,c=desc[h]
            print((b,labels[b][j][1],labels[b][k][1] if k>=0 else 0,a,c),str(w))
        break
```

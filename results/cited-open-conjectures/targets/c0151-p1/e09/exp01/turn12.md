```python
from fractions import Fraction
from itertools import combinations_with_replacement
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

names = r"""G@n^Vk GK]}vK H?LT^nx H?Mm^jz H@Q}~Zr H@UmfZ} H@Un^f{ H@Y]~Zr H@jVVn{ HBfevN{ HBh[~Zr HM^vE]k HM^vE]m HM^vE^Q HMl^fRk HMlm^P\ HMlnfP\ HMl}^PX HMl~eNO HMl~fRF HMnvUNg H[^e|pW""".split()

# Full sign-factor stationarity, now retaining off-diagonal entries.
# q=2/3, U=S_+, p=tr(U^2), Y=ww', K=q sqrt(W) U sqrt(W)/p, H=(U o U)/p.
# SU=U^2 implies (A o K)1=q w; stationarity gives H1=w.
# H-Y PSD: H PSD, H1=w, 1'H1=1. q H-A o K=q(U o S_-)/p PSD.
# For p>q^2, every [[Yij,Kij],[Kij,Hij]] is PSD.
# Four-colorability implies p<= (3/4)tr(S^2)<=1/2, so q/p>=4/3.
# Both K and K-(q/p) A o Y are PSD, hence so is K-(4/3) A o Y.
def run(code,deadline):
    graph=nx.from_graph6_bytes(code.encode()); n=len(graph)
    V=range(n); A=nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    assert max(map(len,nx.find_cliques(graph)))==3
    I,J=np.triu_indices(n); L=len(I); mu=1+(I!=J).astype(np.int64)
    O=np.ones(n,dtype=np.int64); E=np.eye(n,dtype=np.int64)
    Z=np.zeros(L,dtype=np.int64); U=np.ones(L,dtype=np.int64)
    agg=np.array([(I==i).astype(np.int64)+((J==i)&(I!=J)).astype(np.int64) for i in V])
    adj=A[I,J]
    R=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    ind=[s for s,v in enumerate(R) if not v@A@v]
    two={s|t for s in ind for t in ind}; three={s|t for s in two for t in ind}
    assert ((1<<n)-1) in {s|t for s in three for t in ind}
    # Work in raw symmetric entries. Orbit-averaging is valid on the
    # convex system; it does not assert equal weights within vertex orbits.
    aut=list(nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
    canon=[min(tuple(sorted((g[int(i)],g[int(j)]))) for g in aut) for i,j in zip(I,J)]
    rep={s:i for i,s in enumerate(sorted(set(canon)))}
    orb=np.array([rep[s] for s in canon]); N=len(rep)
    def compress(h):
        r=np.zeros(N,dtype=np.int64); np.add.at(r,orb,h); return r
    mass=compress(mu)
    rows=[]; seen=set()
    def add(y,k,h):
        row=np.r_[compress(y),compress(k),compress(h)]
        g=np.gcd.reduce(abs(row))
        if not g:return
        row//=g; key=row.tobytes()
        if key not in seen:
            rows.append(row); seen.add(key)
    def eq(y,k,h):
        add(y,k,h); add(-y,-k,-h)
    for i in V:
        eq(-2*agg[i],3*agg[i]*adj,Z)
        eq(-agg[i],Z,agg[i])
        add(-mu*(I==i)*(J==i),mu*(I==i)*(J==i),Z)
    def sym(h,k): return h[I]*k[J]+h[J]*k[I]
    hs=list(E)
    for t,b in ((0,1),(1,4)):
        hs += [9*(b-t)**2*A[i]-4*b*(b-2*t)*O-4*b*b*E[i] for i in V]
    for h,k in combinations_with_replacement(hs,2):
        v=sym(h,k)
        if np.any(v<0): add(mu*v,Z,Z)
    for i in V: add(mu*(9*sym(O-E[i],A[i])-8),Z,Z)
    for s in sorted(three):
        if all((s|1<<i) not in three for i in V if not (s>>i)&1):
            lost=1-R[s,I]*R[s,J]
            add(mu*(6*adj+3*adj*lost-4),Z,Z)
    # PSD matrix cuts in the seven matrix pencils below.
    def psd(t,v):
        b=mu*v[I]*v[J]
        if t==0: add(b,Z,Z)
        elif t==1: add(Z,b,Z)
        elif t==2: add(-b,Z,b)
        elif t==3: add(Z,-3*b*adj,2*b)
        elif t==4: add(-4*b*adj,3*b,Z)
        elif t==5: add((v*v)@agg,-b,Z)
        else: add(Z,Z,b)
    def soc(t,a,b):
        e=np.zeros(L,dtype=np.int64); e[t]=1
        add(a*a*e,-2*a*b*e,b*b*e)
    for t in range(L):
        for a,b in ((1,1),(1,-1),(2,1),(1,2),(4,3),(3,4),(2,-1)):
            soc(t,a,b)
    for t in range(7):
        psd(t,O)
        for i in V:
            psd(t,E[i])
            for j in range(i):
                psd(t,E[i]+E[j]); psd(t,E[i]-E[j])
    normal=np.r_[mass,np.zeros(2*N+1)]
    for it in range(64):
        rr=np.array(rows); scale=np.max(abs(rr),axis=1)
        F=csr_matrix(rr/scale[:,None])
        sol=linprog(np.r_[np.zeros(3*N),-1.],A_ub=hstack([-F,np.ones((len(rr),1))],format="csr"),
                    b_ub=np.zeros(len(rr)),A_eq=csr_matrix([normal]),b_eq=[1],
                    bounds=[(0,None)]*N+[(-1,1)]*N+[(0,1)]*N+[(None,None)],method="highs-ds")
        assert sol.success,sol.message
        if sol.x[-1]<-1e-10:
            dual=[(i,max(0,round(float(z)*(1<<86)/int(scale[i]))))
                  for i,z in enumerate(-sol.ineqlin.marginals) if z>0]
            vals=[sum(t*int(rr[i,j]) for i,t in dual) for j in range(3*N)]
            # Exact bound: <mass,Y>=<mass,H>=1 and |K_ij|<=1.
            B=max(Fraction(vals[j],int(mass[j])) for j in range(N))
            B+=max(Fraction(vals[2*N+j],int(mass[j])) for j in range(N))
            B+=sum(abs(v) for v in vals[N:2*N])
            if B<0:
                dig=hashlib.sha256(repr([(rows[i].tolist(),t) for i,t in dual]).encode()).hexdigest()[:16]
                return True,(it+1,len(dual),str(B),dig)
        if monotonic()>deadline: break
        old=len(rows)
        def mat(v):
            T=np.zeros((n,n)); T[I,J]=v[orb]; T[J,I]=T[I,J]; return T
        Y,K,H=map(mat,np.split(sol.x[:-1],3)); w=Y.sum(1)
        for t,M in enumerate((Y,K,H-Y,2*H-3*A*K,3*K-4*A*Y,np.diag(w)-K,H)):
            d,B=np.linalg.eigh(M)
            for v in B[:,d < -1e-9].T:
                b=np.rint(500*v/max(abs(v))).astype(np.int64); psd(t,b)
        for t,(i,j) in enumerate(zip(I,J)):
            d,B=np.linalg.eigh([[Y[i,j],K[i,j]],[K[i,j],H[i,j]]])
            if d[0]<-1e-10:
                a,b=np.rint(1000*B[:,0]/max(abs(B[:,0]))).astype(np.int64)
                soc(t,a,-b)
        if len(rows)==old: break
    return False,(it+1,len(rows),float(sol.x[-1]))

start=monotonic(); left=[]
for i,s in enumerate(names):
    budget=min(22.,(271-(monotonic()-start))/(len(names)-i))
    if budget<=0: left.extend(names[i:]);break
    ok,info=run(s,monotonic()+budget)
    if not ok:left.append(s)
    print(s,"CLOSED" if ok else "OPEN",info,flush=True)
print("remaining",left)
```

```python
from itertools import combinations_with_replacement
from fractions import Fraction
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

names = r"""G@n^Vk GK]}vK H?LT^nx H?Mm^jz H@Q}~Zr H@UmfZ} H@Un^f{ H@Y]~Zr H@jVVn{ HBfevN{ HBh[~Zr HM^vE]k HM^vE]m HM^vE^Q HMl^fRk HMlm^P\ HMlnfP\ HMl}^PX HMl~eNO HMl~fRF HMnvUNg H[^e|pW""".split()

# Keep the entire positive sign projector instead of just a scalar
# polynomial majorant. Q=sqrt(W) P_+ sqrt(W), Y=ww', T[k]=w_k Q.
# Then (A Q A)_ii=p at EVERY positive cell, not merely <= a degree bound.
def run(code,deadline):
    graph=nx.from_graph6_bytes(code.encode()); n=len(graph); V=range(n)
    A=nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    assert max(map(len,nx.find_cliques(graph)))==3
    aut=list(nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
    slots={}
    def index(k,i,j):
        key=min((g[k] if k>=0 else -1,min(g[i],g[j]),max(g[i],g[j])) for g in aut)
        return slots.setdefault(key,len(slots))
    iy=np.array([[index(-1,i,j) for j in V] for i in V])
    ny=len(slots)
    it=np.array([[[index(k,i,j) for j in V] for i in V] for k in V])
    N=len(slots); unit=np.eye(N,dtype=np.int64)
    Y=unit[iy]; T=unit[it]
    w=Y.sum(1); mass=w.sum(0); Q=T.sum(0)
    D=np.eye(n,dtype=np.int64)[:,:,None]*w[:,None,:]
    Dk=np.eye(n,dtype=np.int64)[None,:,:,None]*Y[:,:,None,:]
    B=np.einsum("ik,ikjl->ijl",A,T)
    AY=A[:,:,None]*Y
    # B=W A Q=sqrt(W) S_+ sqrt(W); C=B-W A W is the negative part.
    C=B-AY
    pdiag=np.einsum("ij,kjhl,ih->kil",A,T,A)
    v=pdiag[:,0,:]; objective=v.sum(0)
    sqdiag=np.einsum("ij,jil->il",A,Q)
    eqs=[]; rows=[]; eqkeys=set(); keys=set()
    def add(row,eq=False):
        dv=np.gcd.reduce(abs(row))
        if not dv:return
        z=row//dv
        if eq and z[np.flatnonzero(z)[0]]<0:z=-z
        s=z.tobytes()
        bank,seen=(eqs,eqkeys) if eq else (rows,keys)
        if s not in seen:
            bank.append(z);seen.add(s)
    for i in V:
        for j in range(i):
            add(B[i,j]-B[j,i],True)
        for j in V:
            add(pdiag[i,j]-v[i],True)
        add((A[i,:,None]*B[i]).sum(0)-v[i],True)
        add(9*v[i]-4*w[i])
        add(2*sqdiag[i]-3*v[i])
        # Every normalized negative eigenvalue is >=-1/2:
        # split a unit vector by sign, bound all opposite-sign edges
        # by the complete bipartite sum, then use Cauchy--Schwarz.
        add(sqdiag[i]-2*AY[i].sum(0)+2*v[i])
    E=np.eye(n,dtype=np.int64); O=np.ones(n,dtype=np.int64)
    H=list(E)
    for a,b in ((0,1),(1,4)):
        H.extend(9*(b-a)**2*A[i]-4*b*(b-2*a)*O-4*b*b*E[i] for i in V)
    for h,k in combinations_with_replacement(H,2):
        add(np.einsum("i,ijl,j->l",h,Y,k))
    for i in V:
        add(9*np.einsum("i,ijl,j->l",O-E[i],Y,A[i])-4*mass)
    for s in range(1,1<<n):
        h=np.array([(s>>i)&1 for i in V])
        if (h@A@h)==0:
            rest=graph.subgraph([i for i in V if not h[i]])
            # Only use a deletion if the retained graph actually is 3-colorable.
            if len(rest)==0:continue
            R=list(rest)
            ind=[u for u in range(1<<len(R)) if all(
                not ((u>>a)&(u>>b)&1) for a in range(len(R)) for b in range(a)
                if A[R[a],R[b]])]
            two={u|v0 for u in ind for v0 in ind}
            if any((((1<<len(R))-1)^u) in two for u in ind):
                lost=1-np.outer(O-h,O-h)
                add(np.einsum("ij,ijl->l",6*A+3*A*lost-4,Y))
    pencils=[Y,Q,D-Q,B,C,2*Q-3*B,D-Q-2*C]
    for h in H:
        T0=np.einsum("i,ijkl->jkl",h,T)
        D0=np.einsum("i,ijkl->jkl",h,Dk)
        pencils.extend((T0,D0-T0))
    M=np.stack(pencils)
    for i in V:
        for h in M[:,i,i]:add(h)
    for t,P in enumerate(M):
        for i in V:
            for j in range(i):
                if t>=7+2*n:continue
                h=P[i,i]+P[j,j]
                k=P[i,j]+P[j,i]
                add(h+k);add(h-k)
    e=np.asarray(eqs)
    esc=np.max(abs(e),axis=1)
    eqmat=csr_matrix(np.vstack((mass,e/esc[:,None])))
    erhs=np.r_[1,np.zeros(len(e))]
    for j in range(55):
        rr=np.asarray(rows); scale=np.max(abs(rr),axis=1)
        sol=linprog(-objective.astype(float),A_ub=csr_matrix(-rr/scale[:,None]),
            b_ub=np.zeros(len(rr)),A_eq=eqmat,b_eq=erhs,
            bounds=[(0,1)]*ny+[(-1,1)]*(N-ny),method="highs-ds")
        # A separate feasibility objective allows even an empty necessary region
        # to furnish an integer Farkas witness.
        if not sol.success:
            eqfull=np.c_[eqmat.toarray(),np.zeros(len(erhs))]
            sol=linprog(np.r_[np.zeros(N),-1.],A_ub=csr_matrix(np.c_[-rr/scale[:,None],np.ones(len(rr))]),
                        b_ub=np.zeros(len(rr)),A_eq=csr_matrix(eqfull),b_eq=erhs,
                        bounds=[(0,1)]*ny+[(-1,1)]*(N-ny)+[(None,None)],method="highs-ds")
            if not sol.success:return False,("solver",sol.message)
            target=np.zeros(N,dtype=np.int64); threshold=0
        else:
            target=9*objective; threshold=4
        z=sol.x[:N]
        if (not threshold) or 9*float(objective@z)<4+1e-8:
            unitd=1<<65
            factor=9 if threshold else 1
            iq=[(i,max(0,round(float(a)*factor*unitd/int(scale[i]))))
                for i,a in enumerate(-sol.ineqlin.marginals) if a>0]
            # Equality coefficients may have either sign; verify the resulting
            # vector independently of conventions or floating LP accuracy.
            ie=[(i,round(float(a)*factor*unitd/int(esc[i])))
                for i,a in enumerate(sol.eqlin.marginals[1:]) if a]
            for sign in (-1,1):
                co=[unitd*int(c) for c in target]
                for bank,ls,sg in ((rr,iq,1),(e,ie,sign)):
                    for i,t in ls:
                        for k in np.flatnonzero(bank[i]):
                            co[k]+=sg*t*int(bank[i,k])
                # Nonnegative Y of mass one, and |T_ijk|<=1. All entries
                # are orbit-averaged variables, not orbit-symmetric weights.
                upper=max(Fraction(co[i],int(mass[i])) for i in range(ny))+sum(map(abs,co[ny:]))
                if upper < threshold*unitd:
                    digest=hashlib.sha256(repr((iq,ie,sign,co)).encode()).hexdigest()[:16]
                    return True,(j+1,N,len(iq),len(ie),str(upper/(9*unitd)) if threshold else "empty",digest)
        if monotonic()>deadline: break
        old=len(rows)
        numeric=M@z
        ds,Us=np.linalg.eigh((numeric+numeric.transpose(0,2,1))/2)
        for t,k in zip(*np.where(ds < -1e-8)):
            v0=Us[t,:,k]
            a=np.rint(v0/max(abs(v0))*256).astype(np.int64)
            add(np.einsum("i,ijl,j->l",a,M[t],a))
        if old==len(rows):break
    return False,(j+1,N,len(rows),float(objective@z))

start=monotonic(); left=[]
for i,s in enumerate(names):
    budget=min(24.,(270-(monotonic()-start))/(len(names)-i))
    if budget<=0:left.extend(names[i:]);break
    ok,ans=run(s,monotonic()+budget)
    if not ok:left.append(s)
    print(s,"CLOSED" if ok else "OPEN",ans,flush=True)
print("remaining boundary classes",left)
```

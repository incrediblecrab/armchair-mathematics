```python
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()

# Independently test the full ten-variable stationary equations, looking for
# a uniform *strict margin* below 4/9, not a margin on sampled fibers.
def test(code,tau,deadline,control=False):
    G=nx.from_graph6_bytes(code.encode()); n=len(G); V=range(n)
    assert max(map(len,nx.find_cliques(G)))==3
    A=nx.to_numpy_array(G,nodelist=V,dtype=np.int64)
    aut=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    slots={}
    def ix(k,i,j):
        s=min((g[k] if k>=0 else -1,min(g[i],g[j]),max(g[i],g[j])) for g in aut)
        return slots.setdefault(s,len(slots))
    iy=np.array([[ix(-1,i,j) for j in V] for i in V]); ny=len(slots)
    it=np.array([[[ix(k,i,j) for j in V] for i in V] for k in V]); N=len(slots)
    unit=np.eye(N,dtype=np.int64); E=np.eye(n,dtype=np.int64); one=np.ones(n,dtype=np.int64)
    Y=unit[iy]; T=unit[it]; w=Y.sum(1); mass=w.sum(0)
    # Q = sqrt(W) P_+ sqrt(W); T[k] = w_k Q; Y_ij = w_i w_j.
    Q=T.sum(0); D=E[:,:,None]*w[:,None,:]
    Dk=E[None,:,:,None]*Y[:,:,None,:]
    B=np.einsum("ik,ikjl->ijl",A,T); C=B-A[:,:,None]*Y
    pv=np.einsum("ij,kjhl,ih->kil",A,T,A); v=pv[:,0,:]
    diag=np.einsum("ij,jil->il",A,Q)
    rows=[]; eqs=[]; keys=set(); eqkeys=set()
    def add(row,eq=False):
        dv=np.gcd.reduce(abs(row))
        if not dv:return
        z=row//dv
        if eq and z[np.flatnonzero(z)[0]]<0:z=-z
        key=z.tobytes(); bank,seen=(eqs,eqkeys) if eq else (rows,keys)
        if key not in seen:bank.append(z);seen.add(key)
    h,k=tau.numerator,tau.denominator
    beta=tau*F(9,4)
    for i in V:
        for j in range(i):add(B[i,j]-B[j,i],True)
        for j in V:add(pv[i,j]-v[i],True)
        add((A[i,:,None]*B[i]).sum(0)-v[i],True)
        add(k*v[i]-h*w[i])
        add(2*diag[i]-3*v[i])
        add(diag[i]-2*(A[i,:,None]*Y[i]).sum(0)+2*v[i])
        # Exact necessary degree inequality: d_i*(1-beta*w_i) >= tau.
        den=lcm(beta.denominator,k)
        add(den*(A[i]@w)-int(den*beta)*(A[i]@Y[i])-int(den*tau)*mass)
    H=list(E)
    for a in (F(0),F(1,4)):
        coeff=[(1-beta*a)**2,-tau*(1-2*beta*a),-tau*beta]
        den=lcm(*(c.denominator for c in coeff))
        aa,bb,cc=[int(c*den) for c in coeff]
        H.extend(aa*A[i]+bb*one+cc*E[i] for i in V)
    for f,g in combinations_with_replacement(H,2):
        add(np.einsum("i,ijl,j->l",f,Y,g))
    # No deletion, fractional coloring, moment-gap, or fitted Gram rows.
    pencils=[Y,Q,D-Q,B,C,2*Q-3*B,D-Q-2*C]
    for f in H:
        U=np.einsum("i,ijkl->jkl",f,T)
        D0=np.einsum("i,ijkl->jkl",f,Dk)
        pencils.extend((U,D0-U))
    P=np.stack(pencils)
    for i in V:
        for r in P[:,i,i]:add(r)
        for j in range(i):
            for M in P[:7+2*n]:
                a=M[i,i]+M[j,j]; b=M[i,j]+M[j,i]
                add(a+b);add(a-b)
    eq=np.array(eqs); esc=np.max(abs(eq),axis=1)
    if control:
        assert n==3 and tau<=F(4,9)
        z27=np.r_[np.full(ny,3),np.ones(N-ny,dtype=int)]
        assert mass@z27==27 and not np.any(eq@z27)
        assert np.min(np.array(rows)@z27)>=0
        mp=P@z27
        # Exact PSD check for every 3x3 matrix via all principal minors.
        from itertools import combinations
        import sympy as sp
        for M in mp:
            assert np.array_equal(M,M.T)
            for s in (1,2,3):
                for I in combinations(V,s):
                    assert sp.Matrix(M[np.ix_(I,I)].tolist()).det()>=0
        return ("balanced triangle feasible exactly",len(rows),len(eq),len(P))
    eqmat=csr_matrix(np.c_[np.vstack([mass,eq/esc[:,None]]),np.zeros(len(eq)+1)])
    for step in range(35):
        rr=np.array(rows); scale=np.max(abs(rr),axis=1)
        ineq=hstack([csr_matrix(-rr/scale[:,None]),np.ones((len(rr),1))],format="csr")
        sol=linprog(np.r_[np.zeros(N),-1.],A_ub=ineq,b_ub=np.zeros(len(rr)),
                    A_eq=eqmat,b_eq=np.r_[1,np.zeros(len(eq))],
                    bounds=[(0,1)]*ny+[(-1,1)]*(N-ny)+[(None,None)],method="highs-ds")
        if not sol.success:return ("solver did not certify",sol.message)
        if sol.x[-1]<-1e-10:
            K=1<<80
            iq=[(i,max(0,round(float(z)*K/int(scale[i]))))
                for i,z in enumerate(-sol.ineqlin.marginals) if z>0]
            ie=[(i,round(float(z)*K/int(esc[i])))
                for i,z in enumerate(sol.eqlin.marginals[1:]) if z]
            for sign in (-1,1):
                co=[0]*N
                for mat,ls,sgn in ((rr,iq,1),(eq,ie,sign)):
                    for i,t in ls:
                        for j in np.flatnonzero(mat[i]):co[j]+=sgn*t*int(mat[i,j])
                upper=max(F(co[j],int(mass[j])) for j in range(ny))+sum(map(abs,co[ny:]))
                if upper<0:
                    sig=hashlib.sha256(repr((iq,ie,sign,co)).encode()).hexdigest()[:16]
                    return ("CLOSED",step+1,N,len(iq),len(ie),str(upper),sig)
        if monotonic()>deadline:break
        old=len(rows); val=P@sol.x[:-1]
        d,U=np.linalg.eigh((val+val.transpose(0,2,1))/2)
        for t,j in zip(*np.where(d < -1e-9)):
            a=U[t,:,j]; a=np.rint(384*a/max(abs(a))).astype(np.int64)
            add(np.einsum("i,ijl,j->l",a,P[t],a))
        if len(rows)==old:break
    return ("OPEN",step+1,N,len(rows),float(sol.x[-1]))

start=monotonic()
print(test("Bw",F(4,9),start+10,True),flush=True)
closed=[]; left=[]
for i,s in enumerate(names):
    budget=min(23.,(271-(monotonic()-start))/(len(names)-i))
    if budget<=0:left.extend(names[i:]);break
    ans=test(s,F(7,16),monotonic()+budget)
    (closed if ans[0]=="CLOSED" else left).append(s)
    print(s,"threshold 7/16",ans,flush=True)
print("strict stationary bound 7/16 certified",len(closed),"of",len(names),
      "; still relying on original 4/9 certificates:",left)
```

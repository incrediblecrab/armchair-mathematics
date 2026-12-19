```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement as cwr, permutations
from math import lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

names = r"""G@n^Vk GBJ^^c GBh^^c GK]}vK H?LT^nx H?Mm^jz H@Q}~Zr H@UmfZ} H@Un^f{ H@Y]~Zr H@jVVn{ HBfevN{ HBh[~Zr HM^vE]k HM^vE]m HM^vE^Q HMl^fRk HMlm^P\ HMlnfP\ HMl}^PX HMl~eNO HMl~fRF HMnvUNg H[^e|pW""".split()

@lru_cache(None)
def layout(n):
    I,J = np.triu_indices(n)
    pairs = list(zip(I,J))
    Q = list(cwr(range(n),4))
    qi = {q:i for i,q in enumerate(Q)}
    scale = np.array([24//len(set(permutations(q))) for q in Q],dtype=np.int64)
    idx = np.array([[qi[tuple(sorted(t+u))] for u in pairs] for t in pairs])
    m = 1+(I!=J).astype(np.int64)
    fac = scale[idx]*m[:,None]*m[None,:]
    abcd = np.indices((n,)*4).reshape(4,-1)
    scatter = np.array([qi[tuple(sorted(t))] for t in zip(*abcd)])
    return I,J,Q,idx,m,fac,abcd,scatter,scale

def ints(c):
    d=lcm(*(F(x).denominator for x in c))
    return [int(x*d) for x in c]

def run(code,deadline):
    graph=nx.from_graph6_bytes(code.encode())
    n=len(graph); allv=(1<<n)-1; V=range(n)
    assert max(map(len,nx.find_cliques(graph)))==3
    A=nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    O=np.ones(n,dtype=np.int64); E=np.eye(n,dtype=np.int64)
    I,J,Q,idx,m,fac,(a,b,c,d),scatter,scale4=layout(n)
    L=len(I); one=np.ones(L,dtype=np.int64)
    aut=list(nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
    canon=[min(tuple(sorted(g[i] for i in q)) for g in aut) for q in Q]
    reps={q:i for i,q in enumerate(sorted(set(canon)))}
    orb=np.array([reps[q] for q in canon]); sz=np.bincount(orb)
    den=lcm(*map(int,sz)); N=len(sz)
    rows=[]; seen=set()

    def add(r):
        assert len(Q)*int(abs(r).max())*den < 2**63
        h=np.zeros(N,dtype=np.int64)
        np.add.at(h,orb,r)
        h*=den//sz
        div=np.gcd.reduce(abs(h))
        if not div or h.min()>=0: return
        h//=div
        key=h.tobytes()
        if key not in seen:
            rows.append(h); seen.add(key)

    def pack(z):
        r=np.zeros(len(Q),dtype=np.int64)
        np.add.at(r,scatter,z)
        return r*scale4

    def product(h,k):
        assert 24*int(abs(h).max())*int(abs(k).max())<2**62
        r=np.zeros(len(Q),dtype=np.int64)
        np.add.at(r,idx.ravel(),(fac*h[:,None]*k[None,:]).ravel())
        return r

    def sym(h,k): return h[I]*k[J]+h[J]*k[I]

    # Every fraction is proved by an explicit feasible independent-set cover.
    # chi_v <= chi_f, also for every independent-cell blow-up. Interlacing
    # then gives p <= P - P_H/chi_f(H) for each induced H.
    R=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    ind=[s for s,z in enumerate(R) if not (z@A@z)]
    two={s|t for s in ind for t in ind}
    three={s|t for s in two for t in ind}
    four={s|t for s in three for t in ind}
    triangles=[sum(1<<i for i in q) for q in nx.enumerate_all_cliques(graph) if len(q)==3]
    chi={}
    for s in range(1,allv+1):
        chrom=next((k for k,S in enumerate((set(ind),two,three,four),1) if s in S),n)
        if chrom<=2 or (chrom==3 and any(s&t==t for t in triangles)):
            chi[s]=F(chrom)
            continue
        ii=[u for u in ind if u and not (u&~s)]
        ii=[u for u in ii if not any(u!=v and u&v==u for v in ii)]
        present=np.flatnonzero(R[s])
        C=R[ii][:,present].T
        sol=linprog(np.ones(len(ii)),A_ub=-C,b_ub=-np.ones(len(present)),method="highs")
        assert sol.success
        weights=[F(float(z)).limit_denominator(120) for z in sol.x]
        coverage=min(sum(weights[t] for t in np.flatnonzero(row)) for row in C)
        assert coverage>0 and min(weights)>=0
        chi[s]=min(F(chrom),sum(weights)/coverage)
    masks=[s for s in chi if chi[s]>1 and not any(
           s!=t and s&t==s and chi[t]<=chi[s] for t in chi)]
    base=[9*sym(O-E[i],A[i])-8 for i in V]
    for s in masks:
        h,k=chi[s].as_integer_ratio()
        kept=R[s,I]*R[s,J]
        base.append(9*A[I,J]*(h-k*kept)-4*h)
    # Weighted Turan on the whole graph and on every triangle-free link.
    extra=[2-3*A[I,J]]
    for i in V:
        extra.append(A[i,I]*A[i,J]*(1-2*A[I,J]))
    for j,u in enumerate(base):
        add(product(u,one))
        for t in range(j+1): add(product(u,base[t]))
        for v in extra: add(product(u,v))
    H=list(E)
    for z,v in ((0,1),(1,4)):
        H.extend(9*(v-z)**2*A[i]-4*v*(v-2*z)*O-4*v*v*E[i] for i in V)
    valid=base+extra+[sym(h,k) for h,k in cwr(H,2)
                      if not (np.all(h>=0) and np.all(k>=0))]
    for i in V:
        P0=A[i,a]; P1=P0*A[a,b]*A[b,i]
        P2=P0*A[a,b]*A[b,c]*A[c,i]
        P3=P0*A[a,b]*A[b,c]*A[c,d]*A[d,i]
        P=list(map(pack,(P0,P1,P2,P3)))
        for ell in (1,2,3,4,6,9,15):
            r=F(2,3); u=(1-(1+ell*r)**-2)/r
            h=ints([1,2*ell-u,ell*ell-2*ell*u,-ell*ell*u,F(-4,9)])
            add(sum(h[j]*P[j] for j in range(4))+24*h[4])

    # Quartic necessary rows with no unknown Perron root: replace the
    # convex 2u*rho^3+u^2*rho^4 by its tangent evaluated at P <= rho.
    T2=pack(A[a,b]); T3=pack(A[a,b]*A[b,c]*A[c,a])
    T4=pack(A[a,b]*A[b,c]*A[c,d]*A[d,a])
    for u in (1,2,3,4,6):
        for r in (F(1,2),F(4,7),F(3,5),F(5,8),F(13,20),F(2,3)):
            v=6*u*r*r+4*u*u*r**3
            h=ints([1-v,2*u,u*u,r*v-2*u*r**3-u*u*r**4-F(4,9)])
            add(h[0]*T2+h[1]*T3+h[2]*T4+24*h[3])

    gramseen=set()
    def gram(w):
        r=np.sqrt(np.maximum(w,1e-8))
        ev,U=np.linalg.eigh((r[:,None]*A)*r)
        Z=np.rint(32*U*np.sqrt(np.maximum(0,-ev))/r[:,None]).astype(np.int64)
        if int(abs(Z).max())>350: return
        M=(1024*A+Z@Z.T)[I,J]
        if int(abs(M).max())>12000: return
        h=9*M*M-4*32**4
        key=h.tobytes()
        if key not in gramseen:
            valid.append(h); gramseen.add(key); add(product(h,one))
    gram(O/n)
    for it in range(32):
        Z=np.array(rows)
        scale=np.max(abs(Z),axis=1); mat=csr_matrix(Z/scale[:,None])
        sol=linprog(np.r_[np.zeros(N),-1.],A_ub=hstack([-mat,np.ones((len(Z),1))],format="csr"),
                    b_ub=np.zeros(len(Z)),A_eq=csr_matrix([np.r_[np.ones(N),0]]),b_eq=[1],
                    bounds=[(0,None)]*N+[(None,None)],method="highs-ds")
        if not sol.success: return False,sol.message
        if sol.x[-1]<1e-8:
            dual=[(i,max(0,round(float(z)*(1<<88)/int(scale[i]))))
                  for i,z in enumerate(-sol.ineqlin.marginals) if z>0]
            vals=[sum(t*int(Z[i,j]) for i,t in dual) for j in range(N)]
            if max(vals)<=0 and min(vals)<0:
                dig=hashlib.sha256(repr([(rows[i].tolist(),t) for i,t in dual]).encode()).hexdigest()[:16]
                return True,(str(chi[allv]),len(masks),it+1,len(dual),max(vals),dig)
        if monotonic()>deadline: break
        old=len(rows); x=sol.x[:N][orb]/sz[orb]
        M=(fac/24)*x[idx]; y=M.sum(1)
        def marginal(y):
            Y=np.zeros((n,n)); Y[I,J]=y/m; Y[J,I]=Y[I,J]
            return Y.sum(1)
        gram(marginal(y))
        for t in np.argsort(-y)[:4]:
            if y[t]>1e-8: gram(marginal(M[:,t]/y[t]))
        U=np.stack(valid); Un=U/np.maximum(1,abs(U).max(1))[:,None]
        S=Un@M
        for t in range(L):
            for j in np.argsort(S[:,t])[:5]:
                if S[j,t]<-1e-11:
                    row=np.zeros(len(Q),dtype=np.int64)
                    row[idx[:,t]]=fac[:,t]*U[j]; add(row)
        mix=S@Un[:len(base)].T
        for z in np.argsort(mix,axis=None)[:100]:
            j,t=np.unravel_index(z,mix.shape)
            if mix[j,t]<-1e-11: add(product(U[j],U[t]))
        ev,U=np.linalg.eigh(M)
        for v in U[:,ev < -1e-8].T[:15]:
            h=np.rint(128*v/max(abs(v))).astype(np.int64)
            add(product(h,h))
        if old==len(rows): break
    return False,(str(chi[allv]),len(masks),it+1,len(rows),float(sol.x[-1]))

start=monotonic(); left=[]
for i,code in enumerate(names):
    budget=min(24.,(273-(monotonic()-start))/(len(names)-i))
    if budget<=0:
        left+=names[i:]; break
    ok,info=run(code,monotonic()+budget)
    if not ok: left.append(code)
    print(code,"CLOSED" if ok else "OPEN",info,flush=True)
print("remaining boundary classes",left,flush=True)
```

```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

names = r"""I?LT]^u}W I@UmfZr~_ IMl~fRFi_ IMl~fRFsO IMl~fRFho IMlne^gVG""".split()
V = range(10)
I,J = np.triu_indices(10)
pairs = list(zip(I,J))
Q = list(combinations_with_replacement(V,4))
qi = {q:i for i,q in enumerate(Q)}
mult = np.array([len(set(permutations(q))) for q in Q],dtype=np.int64)
idx = np.array([[qi[tuple(sorted(t+u))] for u in pairs] for t in pairs])
m2 = 1+(I!=J).astype(np.int64)
fac = (24//mult[idx])*m2[:,None]*m2[None,:]
a,b,c,d = np.indices((10,10,10,10)).reshape(4,-1)
key4 = np.array([qi[tuple(sorted(t))] for t in zip(a,b,c,d)])
G = 32
E = np.eye(10,dtype=np.int64)
O = np.ones(10,dtype=np.int64)

def pack(z):
    r = np.zeros(len(Q),dtype=np.int64)
    np.add.at(r,key4,z)
    return r*(24//mult)

def prodrow(u,v):
    # 24 times a normalized quartic Bernstein coefficient is a
    # nonnegative weighted sum with total weight 24.
    assert 24*int(abs(u).max())*int(abs(v).max()) < 2**62
    r = np.zeros(len(Q),dtype=np.int64)
    np.add.at(r,idx.ravel(),(u[:,None]*v[None,:]*fac).ravel())
    return r

def sym(h,k):
    return h[I]*k[J]+h[J]*k[I]

def solve(name,deadline):
    graph = nx.from_graph6_bytes(name.encode())
    assert max(map(len,nx.find_cliques(graph)))==3
    A = nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    aut = list(nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
    canon = [min(tuple(sorted(g[i] for i in q)) for g in aut) for q in Q]
    reps = {q:i for i,q in enumerate(sorted(set(canon)))}
    orb = np.array([reps[q] for q in canon])
    sizes = np.bincount(orb)
    den = lcm(*map(int,sizes))
    N = len(sizes)
    rows, labels, keys = [], [], set()
    def add(r,label):
        assert len(Q)*int(abs(r).max())*den < 2**63
        h = np.zeros(N,dtype=np.int64)
        np.add.at(h,orb,r)
        h *= den//sizes
        div = np.gcd.reduce(abs(h))
        if not div:
            return False
        h //= div
        k = h.tobytes()
        if k in keys or not np.any(h<0):
            return False
        rows.append(h); labels.append(label); keys.add(k)
        return True

    # Compare sign-factor stationarity with every 3-colorable deletion.
    # A crossing implies 6*P+6*e-4>0 by negative-eigenvalue interlacing
    # and Ando--Lin for the retained 3-colorable subgraph.
    independent = [s for s in range(1024)
                   if all(not A[i,j] for i,j in graph.edges() if (s>>i)&(s>>j)&1)]
    two = {s|t for s in independent for t in independent}
    three = {s|t for s in two for t in independent}
    maximal = [s for s in sorted(three) if all((s|(1<<i)) not in three
               for i in V if not (s>>i)&1)]
    base = [9*sym(O-E[i],A[i])-8 for i in V]
    for s in maximal:
        lost = 1-(((s>>I)&1)*((s>>J)&1))
        base.append(6*A[I,J]+3*A[I,J]*lost-4)
    for i,u in enumerate(base):
        add(prodrow(u,np.ones(55,dtype=np.int64)),("necessary quadratic",i))
        for j in range(i+1):
            add(prodrow(u,base[j]),("quadratic product",i,j))

    H = list(E)
    for z,v in ((0,1),(1,4)):
        H.extend(9*(v-z)**2*A[i]-4*v*(v-2*z)*O-4*v*v*E[i] for i in V)
    valid = list(base)+[sym(h,k) for h,k in combinations_with_replacement(H,2)
                        if not (np.all(h>=0) and np.all(k>=0))]
    for i in V:
        P0=A[i,a]
        P1=P0*A[a,b]*A[b,i]
        P2=P0*A[a,b]*A[b,c]*A[c,i]
        P3=P0*A[a,b]*A[b,c]*A[c,d]*A[d,i]
        P=list(map(pack,[P0,P1,P2,P3]))
        for ell in (1,2,3,4,6,9,15):
            R=Fraction(2,3)
            u=(1-(1+ell*R)**-2)/R
            co=[Fraction(1),2*ell-u,ell*ell-2*ell*u,-ell*ell*u,Fraction(-4,9)]
            D=lcm(*(x.denominator for x in co))
            h=[int(x*D) for x in co]
            add(sum(h[j]*P[j] for j in range(4))+24*h[4],("stationarity",i,ell))
    gramkeys=set()
    def grams(Y):
        w=np.maximum(Y.sum(1),1e-6)
        r=np.sqrt(w)
        ev,U=np.linalg.eigh((r[:,None]*A)*r)
        B=U*np.sqrt(np.maximum(0,-ev))/r[:,None]
        C=B@B.T
        def addC(C):
            ev,U=np.linalg.eigh(C)
            Z=np.rint(G*U*np.sqrt(np.maximum(ev,0))).astype(np.int64)
            M=(G*G*A+Z@Z.T)[I,J]
            if int(abs(M).max())>10000:
                return
            g=9*M*M-4*G**4
            if g.tobytes() not in gramkeys:
                gramkeys.add(g.tobytes());valid.append(g)
                add(prodrow(g,np.ones(55,dtype=np.int64)),("Gram",len(valid)-1))
        addC(C)
        L=max(float(Y.max()),1e-9)
        B=C.copy()
        for k in range(50):
            ev,U=np.linalg.eigh(B-Y*(B+A)/L)
            T=(U*np.maximum(0,ev))@U.T
            B=T+k/(k+3)*(T-C)
            C=T
        addC(C)
    grams(np.ones((10,10))/100)
    for it in range(55):
        if it and monotonic()>deadline:
            break
        Z=np.array(rows)
        scale=np.max(abs(Z),axis=1)
        F=csr_matrix(Z/scale[:,None])
        res=linprog(np.r_[np.zeros(N),-1.],A_ub=hstack([-F,np.ones((len(rows),1))],format="csr"),
                    b_ub=np.zeros(len(rows)),A_eq=csr_matrix([np.r_[np.ones(N),0]]),
                    b_eq=[1],bounds=[(0,None)]*N+[(None,None)],method="highs-ds")
        if not res.success:
            return ("LP failure",res.message)
        if res.x[-1]<1e-9:
            dual=[(i,max(0,round(float(z)*(1<<88)/int(scale[i]))))
                  for i,z in enumerate(-res.ineqlin.marginals) if z>0]
            s=[sum(z*int(Z[i,j]) for i,z in dual) for j in range(N)]
            if max(s)<0:
                digest=hashlib.sha256(repr([(rows[i].tolist(),z) for i,z in dual]).encode())
                types={k:sum(labels[i][0]==k for i,z in dual) for k in sorted({labels[i][0] for i,z in dual})}
                return ("CLOSED","aut",len(aut),"quartic orbits",N,"iterations",it+1,
                        "dual rows",types,"max coefficient",max(s),"hash",digest.hexdigest()[:16])
        x=res.x[:N][orb]/sizes[orb]
        M=(fac/24)*x[idx]
        y=M.sum(1)
        def mat(y):
            Y=np.zeros((10,10));Y[I,J]=y/m2;Y[J,I]=Y[I,J]
            return Y
        old=len(rows)
        grams(mat(y))
        for t in np.argsort(-y)[:5]:
            if y[t]>1e-6:
                grams(mat(M[:,t]/y[t]))
        U=np.stack(valid)
        Un=U/np.maximum(1,abs(U).max(1))[:,None]
        S=Un@M
        for t in range(55):
            for j in np.argsort(S[:,t])[:5]:
                if S[j,t]<-1e-10:
                    row=np.zeros(len(Q),dtype=np.int64)
                    row[idx[:,t]]=fac[:,t]*U[j]
                    add(row,("localized",int(j),t))
        mix=S@Un[:len(base)].T
        for z in np.argsort(mix,axis=None)[:100]:
            j,t=np.unravel_index(z,mix.shape)
            if mix[j,t]<-1e-10:
                add(prodrow(U[j],U[t]),("mixed",int(j),int(t)))
        ev,U=np.linalg.eigh(M)
        for v in U[:,ev < -1e-8].T[:15]:
            h=np.rint(128*v/max(abs(v))).astype(np.int64)
            add(prodrow(h,h),("square",))
        if old==len(rows):
            break
    return ("OPEN","aut",len(aut),"quartic orbits",N,"iterations",it+1,
            "rows",len(rows),"margin",round(float(res.x[-1]),9))

start=monotonic()
for n,name in enumerate(names):
    budget=(272-(monotonic()-start))/(len(names)-n)
    if budget<=0:break
    print(name,solve(name,monotonic()+budget),flush=True)
```

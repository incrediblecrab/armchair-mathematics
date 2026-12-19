```python
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, hstack

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()
V = range(10)
I,J = np.triu_indices(10)
pairs = list(zip(I,J))
Q = list(combinations_with_replacement(V,4))
qi = {q:i for i,q in enumerate(Q)}
mult = np.array([len(set(permutations(q))) for q in Q],dtype=np.int64)
idx = np.array([[qi[tuple(sorted(t+u))] for u in pairs] for t in pairs])
m2 = 1+(I!=J).astype(np.int64)
fac = (24//mult[idx])*m2[:,None]*m2[None,:]
N = len(Q)
G = 64
E = np.eye(10,dtype=np.int64)
O = np.ones(10,dtype=np.int64)
a,b,c,d = np.indices((10,10,10,10)).reshape(4,-1)
key4 = np.array([qi[tuple(sorted(t))] for t in zip(a,b,c,d)])
def pack(z):
    r = np.zeros(N,dtype=np.int64)
    np.add.at(r,key4,z)
    return r*(24//mult)
def pairprod(M):
    r = np.zeros(N,dtype=np.int64)
    np.add.at(r,idx.ravel(),(M*fac).ravel())
    return r
def sym(h,k):
    return h[I]*k[J]+h[J]*k[I]

def solve(name,deadline):
    A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),nodelist=V,dtype=np.int64)
    rows, labels, keys = [], [], set()
    def add(r,label):
        t = r.tobytes()
        if t in keys or not np.any(r<0):
            return False
        keys.add(t)
        rows.append(r); labels.append(label)
        return True
    # Stationarity gives p_i=v_i^T P_+ v_i=p for all i, where
    # v_i=sqrt(W) A e_i.  Majorize P_+ by g(S). For l>0,
    # g(x)=(1+l*x)^2(1-u*x), u=(1-(1+l*R)^(-2))/R, R=2/3.
    # g>=0 for x<=0 and log-concavity gives g>=1 between 0 and R.
    for i in V:
        P0=A[i,a]
        P1=P0*A[a,b]*A[b,i]
        P2=P0*A[a,b]*A[b,c]*A[c,i]
        P3=P0*A[a,b]*A[b,c]*A[c,d]*A[d,i]
        P=list(map(pack,[P0,P1,P2,P3]))
        for l in (1,2,3,4,6,9,15):
            R=Fraction(2,3)
            u=(1-(1+l*R)**-2)/R
            co=[Fraction(1),2*l-u,l*l-2*l*u,-l*l*u,Fraction(-4,9)]
            D=lcm(*(x.denominator for x in co))
            h=[int(x*D) for x in co]
            add(sum(h[j]*P[j] for j in range(4))+24*h[4],("spectral row",i,l))
    H=list(E)
    for u,v in [(0,1),(1,4)]:
        H.extend(9*(v-u)**2*A[i]-4*v*(v-2*u)*O-4*v*v*E[i] for i in V)
    valid = [sym(h,k) for h,k in combinations_with_replacement(H,2)
             if not (np.all(h>=0) and np.all(k>=0))]
    valid += [9*sym(O-E[i],A[i])-8 for i in V]
    for j in range(len(valid)-10,len(valid)):
        add(pairprod(np.broadcast_to(valid[j][:,None],(55,55))),("degree",j))
    gramkeys=set()
    def grams(Y):
        w=np.maximum(Y.sum(1),1e-7)
        r=np.sqrt(w)
        ev,U=np.linalg.eigh((r[:,None]*A)*r)
        B=U*np.sqrt(np.maximum(0,-ev))/r[:,None]
        C=B@B.T
        def addC(C):
            ev,U=np.linalg.eigh(C)
            Z=np.rint(G*U*np.sqrt(np.maximum(ev,0))).astype(np.int64)
            M=(G*G*A+Z@Z.T)[I,J]
            assert int(abs(M).max())<100000000
            g=9*M*M-4*G**4
            if g.tobytes() not in gramkeys:
                gramkeys.add(g.tobytes());valid.append(g)
                add(pairprod(np.broadcast_to(g[:,None],(55,55))),("Gram",len(valid)-1))
        addC(C)
        L=max(float(Y.max()),1e-9)
        B=C.copy()
        for k in range(60):
            ev,U=np.linalg.eigh(B-Y*(B+A)/L)
            T=(U*np.maximum(0,ev))@U.T
            B=T+k/(k+3)*(T-C)
            C=T
        addC(C)
    grams(np.ones((10,10))/100)
    for it in range(45):
        if it and monotonic()>deadline:
            break
        Z=np.array(rows)
        scale=np.maximum(1,np.max(abs(Z),axis=1))
        F=csr_matrix(Z/scale[:,None])
        res=linprog(np.r_[np.zeros(N),-1.],
                    A_ub=hstack([-F,np.ones((len(rows),1))],format="csr"),
                    b_ub=np.zeros(len(rows)),A_eq=csr_matrix([np.r_[np.ones(N),0]]),
                    b_eq=[1],bounds=[(0,None)]*N+[(None,None)],method="highs-ds")
        if not res.success:
            return ("LP failure",res.message)
        if res.x[-1]<1e-9:
            dual=[(i,max(0,round(float(z)*(1<<88)/int(scale[i]))))
                  for i,z in enumerate(-res.ineqlin.marginals) if z>0]
            s=[0]*N
            for i,z in dual:
                for j in np.flatnonzero(Z[i]):
                    s[j]+=z*int(Z[i,j])
            if max(s)<0:
                digest=hashlib.sha256(repr([(rows[i].tolist(),z) for i,z in dual]).encode())
                return ("CLOSED",it+1,len(rows),len(dual),max(s),digest.hexdigest()[:16])
        x=res.x[:N]
        M=(fac/24)*x[idx]
        y=M.sum(1)
        def mat(y):
            Y=np.zeros((10,10));Y[I,J]=y/m2;Y[J,I]=Y[I,J]
            return Y
        old=len(rows)
        grams(mat(y))
        for t in np.argsort(-y)[:4]:
            if y[t]>1e-6:
                grams(mat(M[:,t]/y[t]))
        U=np.stack(valid)
        Uscale=np.maximum(1,abs(U).max(1))
        S=(U/Uscale[:,None])@M
        for t in range(55):
            inds=np.argsort(S[:,t])[:3]
            for j in inds:
                if S[j,t]<-1e-10:
                    row=np.zeros(N,dtype=np.int64)
                    row[idx[:,t]]=fac[:,t]*U[j]
                    add(row,("localized",int(j),t))
        ev,U=np.linalg.eigh(M)
        for v in U[:,ev < -1e-7].T[:12]:
            h=np.rint(128*v/max(abs(v))).astype(np.int64)
            add(pairprod(h[:,None]*h[None,:]),("square",))
        if old==len(rows):
            break
    return ("OPEN",it+1,len(rows),round(float(res.x[-1]),8))

start=monotonic()
for n,name in enumerate(names):
    budget=min(20.,(272-(monotonic()-start))/(len(names)-n))
    if budget<=0:break
    print(name,solve(name,monotonic()+budget),flush=True)
```

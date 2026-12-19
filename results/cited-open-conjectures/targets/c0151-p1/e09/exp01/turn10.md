```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from fractions import Fraction
from math import lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

parents = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()

def proper_cores():
    bins = defaultdict(list)
    for code in parents:
        G = nx.from_graph6_bytes(code.encode())
        h = [sum(1<<j for j in G[i]) for i in range(10)]
        ind = [s for s in range(1024) if not any((s>>i)&1 and s&h[i] for i in range(10))]
        two = {s|t for s in ind for t in ind}
        three = {s|t for s in two for t in ind}
        for s in range(1,1023):
            if s in three:
                continue
            cells = {}
            for i in range(10):
                if s>>i&1:
                    cells.setdefault(s&h[i],i)
            B = nx.convert_node_labels_to_integers(G.subgraph(list(cells.values())).copy(),ordering="sorted")
            if not nx.is_connected(B) or not nx.is_connected(nx.complement(B)):
                continue
            key = tuple(sorted((B.degree(i),tuple(sorted(B.degree(j) for j in B[i]))) for i in B))
            if not any(nx.is_isomorphic(B,C) for C in bins[key]):
                bins[key].append(B)
    return sorted(nx.to_graph6_bytes(B,header=False).decode().strip() for v in bins.values() for B in v)

@lru_cache(None)
def layout(n):
    V=range(n)
    I,J=np.triu_indices(n)
    pairs=list(zip(I,J))
    Q=list(combinations_with_replacement(V,4))
    qi={q:i for i,q in enumerate(Q)}
    mult=np.array([len(set(permutations(q))) for q in Q],dtype=np.int64)
    idx=np.array([[qi[tuple(sorted(t+u))] for u in pairs] for t in pairs])
    m=1+(I!=J).astype(np.int64)
    fac=(24//mult[idx])*m[:,None]*m[None,:]
    abcd=np.indices((n,n,n,n)).reshape(4,-1)
    key4=np.array([qi[tuple(sorted(t))] for t in zip(*abcd)])
    return I,J,Q,idx,m,fac,abcd,key4,24//mult

def check(code,deadline):
    graph=nx.from_graph6_bytes(code.encode())
    n=len(graph); V=range(n)
    assert max(map(len,nx.find_cliques(graph)))==3
    A=nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    E=np.eye(n,dtype=np.int64); O=np.ones(n,dtype=np.int64)
    I,J,Q,idx,m,fac,(a,b,c,d),key4,scale4=layout(n)
    L=len(I); U1=np.ones(L,dtype=np.int64)
    aut=list(nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
    canon=[min(tuple(sorted(g[i] for i in q)) for g in aut) for q in Q]
    reps={q:i for i,q in enumerate(sorted(set(canon)))}
    orb=np.array([reps[q] for q in canon]); size=np.bincount(orb)
    den=lcm(*map(int,size)); N=len(size)
    rows=[]; seen=set()
    def add(r):
        assert len(Q)*int(abs(r).max())*den < 2**63
        h=np.zeros(N,dtype=np.int64)
        np.add.at(h,orb,r)
        h*=den//size
        dv=np.gcd.reduce(abs(h))
        if not dv or h.min()>=0: return
        h//=dv
        s=h.tobytes()
        if s not in seen:
            seen.add(s); rows.append(h)
    def pack(z):
        r=np.zeros(len(Q),dtype=np.int64)
        np.add.at(r,key4,z)
        return r*scale4
    def product(h,k):
        assert 24*int(abs(h).max())*int(abs(k).max())<2**62
        r=np.zeros(len(Q),dtype=np.int64)
        np.add.at(r,idx.ravel(),(fac*h[:,None]*k[None,:]).ravel())
        return r
    def sym(h,k): return h[I]*k[J]+h[J]*k[I]
    ind=[s for s in range(1<<n) if all(not ((s>>u)&(s>>v)&1) for u,v in graph.edges())]
    two={s|t for s in ind for t in ind}
    three={s|t for s in two for t in ind}
    maximal=[s for s in sorted(three) if all((s|1<<i) not in three for i in V if not (s>>i)&1)]
    base=[9*sym(O-E[i],A[i])-8 for i in V]
    for s in maximal:
        lost=1-(((s>>I)&1)*((s>>J)&1))
        B=6*A[I,J]+3*A[I,J]*lost-4
        base.append(B)
        if ((1<<n)-1)^s in ind:
            # At a violation: 4*(-D) > 81*e^2, with e=(1/2)w^T(A*lost)w.
            add(16*product(B,U1)-81*product(A[I,J]*lost,A[I,J]*lost))
    for j,u in enumerate(base):
        add(product(u,U1))
        for t in range(j+1): add(product(u,base[t]))
    H=list(E)
    for z,v in ((0,1),(1,4)):
        H.extend(9*(v-z)**2*A[i]-4*v*(v-2*z)*O-4*v*v*E[i] for i in V)
    valid=list(base)+[sym(h,k) for h,k in combinations_with_replacement(H,2)
                      if not (np.all(h>=0) and np.all(k>=0))]
    for i in V:
        P0=A[i,a]; P1=P0*A[a,b]*A[b,i]
        P2=P0*A[a,b]*A[b,c]*A[c,i]
        P3=P0*A[a,b]*A[b,c]*A[c,d]*A[d,i]
        P=list(map(pack,(P0,P1,P2,P3)))
        for ell in (1,2,3,4,6,9,15):
            R=Fraction(2,3); u=(1-(1+ell*R)**-2)/R
            co=[Fraction(1),2*ell-u,ell*ell-2*ell*u,-ell*ell*u,Fraction(-4,9)]
            D=lcm(*(x.denominator for x in co)); h=[int(x*D) for x in co]
            add(sum(h[j]*P[j] for j in range(4))+24*h[4])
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
            valid.append(h); gramseen.add(key); add(product(h,U1))
    gram(O/n)
    for it in range(24):
        Z=np.asarray(rows)
        scale=np.max(abs(Z),axis=1); F=csr_matrix(Z/scale[:,None])
        sol=linprog(np.r_[np.zeros(N),-1.],A_ub=hstack([-F,np.ones((len(Z),1))],format="csr"),
                    b_ub=np.zeros(len(Z)),A_eq=csr_matrix([np.r_[np.ones(N),0]]),b_eq=[1],
                    bounds=[(0,None)]*N+[(None,None)],method="highs-ds")
        if not sol.success: return False,("solver",sol.message)
        if sol.x[-1]<1e-8:
            weights=[(i,max(0,round(float(z)*(1<<86)/int(scale[i]))))
                     for i,z in enumerate(-sol.ineqlin.marginals) if z>0]
            s=[sum(t*int(Z[i,j]) for i,t in weights) for j in range(N)]
            if max(s)<=0 and min(s)<0:
                digest=hashlib.sha256(repr([(rows[i].tolist(),t) for i,t in weights]).encode()).hexdigest()[:16]
                return True,(it+1,len(weights),max(s),digest)
        if monotonic()>deadline: break
        old=len(rows)
        x=sol.x[:N][orb]/size[orb]
        M=(fac/24)*x[idx]
        y=M.sum(1)
        def weights(y):
            Y=np.zeros((n,n)); Y[I,J]=y/m; Y[J,I]=Y[I,J]
            return Y.sum(1)
        gram(weights(y))
        for t in np.argsort(-y)[:3]:
            if y[t]>1e-8: gram(weights(M[:,t]/y[t]))
        U=np.stack(valid); Un=U/np.maximum(1,abs(U).max(1))[:,None]
        S=Un@M
        for t in range(L):
            for j in np.argsort(S[:,t])[:4]:
                if S[j,t]<-1e-11:
                    row=np.zeros(len(Q),dtype=np.int64)
                    row[idx[:,t]]=fac[:,t]*U[j]; add(row)
        mix=S@Un[:len(base)].T
        for z in np.argsort(mix,axis=None)[:65]:
            j,t=np.unravel_index(z,mix.shape)
            if mix[j,t]<-1e-11: add(product(U[j],U[t]))
        ev,U=np.linalg.eigh(M)
        for v in U[:,ev < -1e-8].T[:10]:
            h=np.rint(128*v/max(abs(v))).astype(np.int64)
            add(product(h,h))
        if old==len(rows): break
    return False,(it+1,len(rows),float(sol.x[-1]))

start=monotonic()
cores=proper_cores()
assert len(cores)==150
closed=Counter(); remaining=[]; sig=hashlib.sha256()
for i,code in enumerate(cores):
    budget=min(4.,(272-(monotonic()-start))/(len(cores)-i))
    if budget<=0:
        remaining.extend(cores[i:]); break
    ok,info=check(code,monotonic()+budget)
    if ok:
        closed[ord(code[0])-63]+=1
        sig.update(repr((code,info)).encode())
    else:
        remaining.append(code)
    if i%15==0 or (not ok and len(remaining)<=5):
        print(i+1,code,"closed",ok,info,flush=True)
print("exact boundary closures by order",dict(closed),"aggregate hash",sig.hexdigest(),
      "remaining",remaining,flush=True)
```

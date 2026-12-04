```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from math import comb,isqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack,eye

# Negative supports of the 53 rows are edges of a simple graph G.
# Pin x of maximum (negative,positive) degree; partition the remaining
# coordinates into N=N_G(x) and O. Write S_y for the five pluses of xy.
# If xy is an edge, every xz not marking y forces z in S_y, and every
# yz not marking x does likewise. The two sets of forced z are DISJOINT:
# otherwise xz and yz have no conflict. Thus BOTH stars have a joint
# five-mark budget at their shared edge, not two separate budgets.
R={
20:[(3,8,9),(4,10,12),(5,12,14),(6,15,16),(7,18,19)],
21:[(2,5,7),(3,7,10),(4,9,12),(5,12,15),(6,15,17),(7,18,20),(8,22,22)],
22:[(2,6,8),(3,6,11),(4,9,14),(5,12,16),(6,15,19),(7,18,22),(8,22,24),(9,26,26)],
23:[(2,6,10),(3,6,13),(4,9,15),(5,11,18),(6,14,20),(7,17,22),(8,21,25),(9,26,27)],
24:[(2,7,11),(3,6,13),(4,8,16),(5,11,19),(6,14,21),(7,17,23),(8,21,26),(9,26,28)],
25:[(2,7,12),(3,5,15),(4,8,17),(5,11,20),(6,14,22),(7,17,24),(8,21,26),(9,26,29)],
26:[(1,10,10),(2,8,13),(3,5,15),(4,7,18),(5,10,20),(6,13,23),(7,17,25),(8,21,27),(9,26,29)]}
live={
20:{6:[16]},21:{6:[16,17],7:[18,19,20],8:[22]},
22:{6:list(range(16,20)),7:list(range(18,23)),8:[22,23,24]},
23:{7:list(range(18,23)),8:list(range(22,26)),9:[26,27]},
24:{7:list(range(17,24)),8:list(range(21,26)),9:[26,27]},
25:{7:list(range(18,25)),8:list(range(21,27)),9:[26,27,28]},
26:{7:list(range(21,24)),8:list(range(22,27)),9:[26,27,28]}}
@lru_cache(None)
def C(n,k):
    return comb(int(n),int(k)) if 0<=k<=n else 0
cap=np.array([(1+isqrt(1+8*i))//2 for i in range(531)])
def gc(n,T):
    for s,t in product(range(2),repeat=2):
        if not len(T): break
        I=[(2,2),(s,2),(2,t),(s,t)]
        P=np.array([5-(i==0)-(j==0) for i,j in I])
        M=np.array([2-(i==1)-(j==1) for i,j in I])
        X=np.array([T[:,i,j] for i,j in I])
        h=np.minimum(n-2,np.maximum(np.max((X>0)*(P+M)[:,None],axis=0),cap[(P*M)@X]))
        one=(M==1)@X
        good=((M==0)@X<=1)&(2*(P*(M==1))@X>=one*(one-1))
        for v in np.unique(h):
            ix=np.flatnonzero((h==v)&good)
            if not len(ix):continue
            L=np.array([[C(v-int(p+m),k-int(m)) for p,m in zip(P,M)] for k in range(v+1)])
            Y=X[:,ix]
            ok=(L@Y<=np.array([C(v,k) for k in range(v+1)])[:,None]).all(axis=0)
            for i in np.flatnonzero(M==0):
                for r in (1,2):
                    ok&=(Y[i]==0)|((M==r)@Y<=C(v,r)-C(v-int(P[i]),r))
            good[ix]=ok
        T=T[good]
    return T
def tables(n,a,b):
    chunks=[]
    for e,lo,hi in R[n]:
        for c in range(lo,hi+1):
            if (e,c)>(b,a):continue
            u,v,w,z=np.indices((min(a,c)+1,min(a,e)+1,min(b,c)+1,2)).reshape(4,-1)
            T=np.array([u,v,a-u-v,w,z,b-w-z,c-u-w,e-v-z,53-a-b-c-e+u+v+w+z]).T.reshape(-1,3,3)
            ok=(T.min(axis=(1,2))>=0)&((z==0)|((b+e-2-w-v<=5)&(53-a-c+u-1<=5*b)))
            T=gc(n,T[ok])
            if len(T):chunks.append(T)
    return np.concatenate(chunks) if chunks else np.zeros((0,3,3),int)

def test(n,a,b):
    W=tables(n,a,b)
    if not len(W):return "exact empty"
    # Column state at y: is y in N, and how many S_i contain y?
    N=W[:,1,1]; K=W[:,1,0]
    states=sorted(set(zip(N.tolist(),K.tolist())))
    Z=n-1-b; Q=[a,b,53-a-b]
    # Row states: pivot sign (plus, minus, free), plus and minus counts in N,
    # and, for free rows, the states of the two negative endpoints.
    tt=[]
    for t in range(3):
        for j in range(3-(t==1)):
            if t==1 and j!=1:continue
            for p in range(6-(t==0)):
                if p+j>b or 7-(t!=2)-p-j>Z:continue
                if t!=2:tt.append((t,p,j,None,None));continue
                for u,v in combinations_with_replacement(states,2):
                    if u[0]+v[0]!=j:continue
                    # The b star rows must all be hit either by a plus
                    # neighbor of this row or by a mark on one of its endpoints.
                    if p+u[1]+v[1]<b:continue
                    tt.append((t,p,j,u,v))
    T,P,J=np.array([r[:3] for r in tt]).T
    V=len(W); U=len(tt)
    wc=[];rc=[];bs=[];eql=[]
    def con(w,r,h,eq=False):
        wc.append(csr_matrix(np.broadcast_to(w,(V,)),dtype=np.int64))
        rc.append(csr_matrix(np.broadcast_to(r,(U,)),dtype=np.int64))
        bs.append(int(h));eql.append(eq)
    con(1,0,n-1,True);con(N,0,b,True)
    for t in range(3):
        con(0,T==t,Q[t],True)
        for i,k in enumerate([5-(t==0),2-(t==1)]):
            con(W[:,t,i],0,Q[t]*k,True)
            con(N*W[:,t,i],-(T==t).astype(int)*(P if i==0 else J),0,True)
    for u in states:
        # Count incidences with free negative edges by endpoint state.
        con(((N==u[0])&(K==u[1]))*W[:,2,1],
            np.array([-int(v==u)-int(w==u) for t,p,j,v,w in tt]),0,True)
        if u[0]==0:
            # At an outside vertex y, every free edge from y to i in N
            # requires y in S_i; there are at most K(y) distinct such i.
            con(-((N==0)&(K==u[1])).astype(int)*np.minimum(K,W[:,2,1]),
                np.array([int(t==2 and j==1 and (v==u or w==u)) for t,p,j,v,w in tt]),0)
    # A free N--N edge ij requires BOTH i in S_j and j in S_i;
    # every other pair of N vertices still requires at least one mark.
    con(-N*K,(T==2)&(J==2),-C(b,2))
    x=np.array([[a,0],[0,b],[0,0]])
    for i,j in combinations(range(3),2):
        con(-(W[:,i,0]*W[:,j,1]+W[:,i,1]*W[:,j,0]),0,
            -Q[i]*Q[j]+x[i,0]*x[j,1]+x[i,1]*x[j,0])
    for mask in range(1,8):
        I=[i for i in range(3) if mask>>i&1]
        m=sum(Q[i] for i in I)
        S=W[:,I,:].sum(axis=1);ab=S[:,0]*S[:,1]
        X=x[I].sum(axis=0);h=X[0]*X[1]
        for j in range(5):
            k=C(j+1,2)
            con(-ab-k*(ab>0),0,-C(m,2)-j*m+k+h+k*int(h>0))
    # Restricted layer capacities on the actual neighbor set and its complement.
    for s,i,k in product(range(2),range(b+1),range(Z+1)):
        col=[int(t==s or t==2)*C(b-p-j,i-j)*C(Z-(7-(t!=2)-p-j),k-(2-(t==1)-j))
             for t,p,j,_,_ in tt]
        if any(col):con(0,col,C(b,i)*C(Z,k))
    X=hstack([vstack(wc),vstack(rc)]).tocsr()
    g=np.array(bs);eq=np.array(eql)
    # Separate exactly: signed equality multipliers and nonpositive upper
    # multipliers. Bound the total negative rounding residual by the known
    # total mass in each of the two groups of primal variables.
    H=hstack([X[eq].T,X[~eq].T]).tocsr()
    h=np.r_[g[eq],g[~eq]]
    res=linprog(np.zeros(len(h)),A_ub=vstack([H,-csr_matrix(h)]),
                b_ub=np.r_[np.zeros(V+U),-1],
                bounds=[(None,None)]*eq.sum()+[(None,0)]*(~eq).sum(),method="highs")
    if not res.success:return "open"
    y=np.rint(res.x*10**7).astype(np.int64)
    assert max(map(abs,y))<10**11
    y[eq.sum():]=np.minimum(y[eq.sum():],0)
    # Python-integer arithmetic, including for large layer capacities.
    val=sum(int(c)*int(v) for c,v in zip(h,y))
    def rowdot(i):
        j,k=H.indptr[i:i+2]
        return sum(int(z)*int(y[v]) for z,v in zip(H.data[j:k],H.indices[j:k]))
    # Fast path when every possible absolute row sum is safely below int64 max.
    if int(abs(H).sum(axis=1).max())*int(max(map(abs,y)))<2**62:
        w=H@y; m1=int(w[:V].max());m2=int(w[V:].max())
    else:
        m1=max(map(rowdot,range(V)));m2=max(map(rowdot,range(V,V+U)))
    return "exact" if val>(n-1)*m1+53*m2 else "inexact"
for n in [20,26,21,25,22,24,23]:
    for b,aa in live[n].items():
        print(n,b,[(a,test(n,a,b)) for a in aa],flush=True)
```

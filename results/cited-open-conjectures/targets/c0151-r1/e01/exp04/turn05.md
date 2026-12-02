```python
import itertools as it
import math
import time
import hashlib
from functools import reduce
import numpy as np
import sympy as sp
from scipy import sparse
from scipy.optimize import linprog
from scipy.linalg import qr

start = time.monotonic()
E = list(it.combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
C = np.array([[int(v in e) for e in E] for v in range(7)], dtype=np.int64)
J = np.ones((21,21), dtype=np.int64)
B = J + np.eye(21, dtype=np.int64) - C.T@C
I = np.eye(3, dtype=np.int64)
K = 3*I-1
G = {}
def store(name,H):
    h = H // max(1, int(np.gcd.reduce(np.abs(H.ravel()))))
    G.setdefault(h.tobytes(), (name,h))
def gram(name,N,d):
    store(name, 4*d*d*J-9*(d*B+N)**2)

gram("zero",0*J,1)
for k in range(1,11):
    gram("inc"+str(k),k*(7*C.T@C-4*J),70)
gram("incdiag",7*C.T@C-4*J,15)
for h in range(7):
    D = np.delete(C,h,axis=0)
    for k in (1,2,3,4):
        L = D*np.where(C[h],k,2)
        gram(("six",h,k), L.T@(6*np.eye(6,dtype=np.int64)-1)@L,48)

eq = []
for m in it.combinations(range(21),3):
    ends = set().union(*(set(E[i]) for i in m))
    if len(ends)!=6: continue
    h, = set(range(7))-ends
    g = {v:k for k,i in enumerate(m) for v in E[i]}
    for q in (0,1,2,3,4):
        L = []
        for a,b in E:
            if h in (a,b): row = 4*I[g[b if a==h else a]]
            elif g[a]==g[b]: row = 4*I[g[a]]
            else: row = q*(I[g[a]]+I[g[b]])
            L.append(row)
        L = np.array(L)
        gram(("match",m,q),L@K@L.T,48)
    for i in m:
        w = np.zeros(21,dtype=np.int64)
        w[list(m)] = 3
        w[i] = 1
        for v in E[i]: w[idx[tuple(sorted((h,v)))]]=1
        eq.append(w)

for a,b in it.combinations(range(21),2):
    if not B[a,b]: continue
    g = {v:k for k,i in enumerate([a,b]) for v in E[i]}
    T = sorted(set(range(7))-set(g))
    for q in (0,1,2,3,4):
        L=[]
        for x,y in E:
            u,v=g.get(x,2),g.get(y,2)
            if u==v: row=4*I[u]
            elif 2 in (u,v): row=4*I[min(u,v)]
            else: row=q*(I[u]+I[v])
            L.append(row)
        L=np.array(L)
        gram(("two",a,b,q),L@K@L.T,48)
    for ra,rb in [(0,0),(0,1),(1,0),(1,1)]:
        V=np.zeros((7,6),dtype=np.int64)
        V[T,4:6]=1
        for j,(i,r) in enumerate([(a,ra),(b,rb)]):
            x,y=E[i]
            V[x,2*j:2*j+2]=[1+r,1-r]
            V[y,2*j:2*j+2]=[1-r,1+r]
        L=C.T@V
        gram(("collapse",a,b,ra,rb),L@(6*np.eye(6,dtype=np.int64)-1)@L.T,48)

ng=len(G)
# Extra columns subtract quadratics known to be nonnegative; these are
# not themselves Gram-gap witnesses. Include weighted Motzkin--Straus:
# r*w'Bw <= (r-1)(sum w)^2 on a support of clique number at most r.
eye=np.eye(21,dtype=np.int64)
for i,j in it.combinations(range(21),2):
    v=eye[i]-eye[j]
    store(("diff",i,j),-np.outer(v,v))
for T in it.combinations(range(7),3):
    st=set(T)
    tri=[i for i,e in enumerate(E) if set(e)<=st]
    for j,e in enumerate(E):
        if st.isdisjoint(e):
            v=eye[j]-eye[tri].sum(axis=0)
            store(("balance",T,j),-np.outer(v,v))
store("MS",3*B-2*J)
for i in range(21):
    for r,D in [(2,B[i]),(3,B[i]+eye[i])]:
        store(("MSnbr",i,r),(r*B-(r-1)*J)*np.outer(D,D))
for h in range(7):
    D=1-C[h]
    store(("MSsix",h),(3*B-2*J)*np.outer(D,D))

names=[n for n,_ in G.values()]
H=np.stack([m for _,m in G.values()])
eq=np.unique(eq,axis=0)
eg=np.stack([(H@w)@w for w in eq])
assert eg.max()==0
ii,jj=np.triu_indices(21)
packed=H[:,ii,jj]*np.where(ii==jj,1,2)
perms=np.array([[idx[tuple(sorted((p[x],p[y])))] for x,y in E]
                for p in it.permutations(range(7))],dtype=np.int8)
print("Gram bank",ng,"auxiliary columns",len(H)-ng,flush=True)

# Rank sorted multisets without allocating a 21**degree lookup table.
reps={0:[()]}
lut={}
def orbit(d):
    if d in lut: return
    if d>1: orbit(d-1)
    tab=np.array([[math.comb(v+i,i+1) for v in range(21)] for i in range(d)],dtype=np.int32)
    lookup=np.full(math.comb(20+d,d),-1,dtype=np.int32)
    out=[]
    positions=np.arange(d)
    for u in reps[d-1]:
        for v in range(21):
            t=tuple(sorted((*u,v)))
            if lookup[tab[positions,t].sum()]>=0: continue
            images=np.sort(perms[:,t],axis=1)
            lookup[tab[positions,images].sum(axis=1)]=len(out)
            out.append(t)
    assert lookup.min()>=0
    reps[d]=out
    lut[d]=(tab,lookup)

def verify(A,ids,x,src):
    act=np.flatnonzero(x>max(x)*1e-10)
    Z=A[:,ids[act]].toarray()
    u=x[act]/max(x)
    def accept(z):
        if min(z)<0 or not any(k and src[c][1]<ng for k,c in zip(z,ids[act])):
            return False
        val=Z.astype(object)@np.array(z,dtype=object)
        if min(val)<0: return False
        terms=[(src[c][0],names[src[c][1]],int(k)) for c,k in zip(ids[act],z) if k]
        print("GLOBAL EXACT CERTIFICATE, terms",len(terms),"min coefficient",min(val),
              "positive rows",sum(val>0),"digest",hashlib.sha256(repr(terms).encode()).hexdigest(),
              flush=True)
        if sum(len(str(k)) for _,_,k in terms)<12000:
            print("terms with primitive orbit columns",terms,flush=True)
        return True
    for den in (1,10,100,1000,10**5,10**8,10**12):
        if accept([int(round(t*den)) for t in u]): return True
    # Recover the exact basic ray using independent tight rows.
    norm=np.maximum(np.abs(Z).max(axis=1),1)
    tight=np.flatnonzero(np.abs((Z/norm[:,None])@u)<1e-8)
    if len(act)>260 or len(tight)<len(act)-1: return False
    if len(act)==1: return accept([1])
    q,r,p=qr((Z[tight]/norm[tight,None]).T,mode="economic",pivoting=True)
    sel=tight[p[:len(act)-1]]
    from sympy.polys.matrices import DomainMatrix
    ker=DomainMatrix.from_Matrix(sp.Matrix(Z[sel])).nullspace().to_Matrix()
    if ker.rows!=1: return False
    z=[int(k) for k in ker]
    g=reduce(math.gcd,z)*(1 if sum(z)>0 else -1)
    return accept([k//g for k in z])

for d in (2,3,4,5,6):
    if time.monotonic()-start>215: break
    orbit(d+2)
    tab,lookup=lut[d+2]
    blocks=[]; src=[]
    for t in reps[d]:
        ids=np.flatnonzero((eg[(eq[:,t]>0).all(axis=1)]==0).all(axis=0))
        if not len(ids): continue
        v=np.sort(np.column_stack((np.tile(t,(len(ii),1)),ii,jj)),axis=1)
        rr=lookup[tab[np.arange(d+2),v].sum(axis=1)]
        order=rr.argsort()
        rows,beg=np.unique(rr[order],return_index=True)
        arr=np.add.reduceat(packed[ids][:,order],beg,axis=1)
        arr//=np.maximum(1,np.gcd.reduce(np.abs(arr),axis=1))[:,None]
        # Never discard a Gram in favor of a same-column auxiliary.
        _,ix=np.unique(arr,axis=0,return_index=True)
        ix=ix[(arr[ix]!=0).any(axis=1)]
        col,row=np.nonzero(arr[ix])
        blocks.append(sparse.csc_matrix((arr[ix[col],row],(rows[row],col)),
                      shape=(len(reps[d+2]),len(ix))))
        src.extend((t,k) for k in ids[ix])
    A=sparse.hstack(blocks,format="csc")
    ids=np.arange(A.shape[1])
    while len(ids):
        a=A[:,ids]
        nopos=np.asarray((a>0).sum(axis=1)).ravel()==0
        keep=np.asarray((a[nopos]<0).sum(axis=0)).ravel()==0
        if keep.all(): break
        ids=ids[keep]
    print("degree",d,"rows",A.shape[0],"columns",A.shape[1],"surviving",len(ids),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not len(ids): continue
    a=A[:,ids]
    scale=np.maximum(1,abs(a).max(axis=1).toarray().ravel())
    a=sparse.diags(1.0/scale)@a
    # Minimize auxiliary mass, fixing Gram mass to one.
    mask=np.array([src[j][1]<ng for j in ids])
    if not mask.any(): continue
    res=linprog((~mask).astype(float),A_ub=-a,b_ub=np.zeros(a.shape[0]),
                A_eq=sparse.csr_matrix(mask[None,:].astype(float)),b_eq=[1.],
                method="highs",options={"time_limit":max(1,min(75,245-(time.monotonic()-start)))})
    print("LP",res.message,flush=True)
    if res.success:
        print("positive entries",sum(res.x>max(res.x)*1e-10),flush=True)
        if verify(A,ids,res.x,src): break
        print("floating solution not certified",flush=True)
```

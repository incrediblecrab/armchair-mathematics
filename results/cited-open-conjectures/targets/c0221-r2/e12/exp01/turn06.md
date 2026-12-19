```python
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix
import time

# Highest-weight blocks for the normalized adjoint pencil.
# An order-s source is a sixth column of degree s, evaluated at column h by J_h.
r=(0,0,1,1,2)
perms=((0,1,2,3,4),(1,0,2,3,4),(0,1,3,2,4),(1,0,3,2,4))
@lru_cache(None)
def comps(k,n):
    if n==1:return ((k,),)
    return tuple((i,)+u for i in range(k+1) for u in comps(k-i,n-1))
@lru_cache(None)
def sheets(w,b):
    # Return standard two-row tableaux by their columns of height two.
    out=[]
    def visit(i,left,xprev,y):
        if i==len(w):
            if left==0:
                top=[j for j in range(len(w)) for _ in range(w[j]-y[j])]
                bot=[j for j in range(len(w)) for _ in range(y[j])]
                out.append((sum(c<<(5*j) for j,c in enumerate(y)),tuple(zip(top,bot))))
            return
        for c in range(min(left,w[i],xprev-(b-left))+1):
            visit(i+1,left-c,xprev+w[i]-c,y+(c,))
    visit(0,b,0,())
    return tuple(out)
@lru_cache(None)
def expansion(pairs):
    if not pairs:return {0:1}
    i,j=pairs[-1];a=1<<(5*i);b=1<<(5*j);out={}
    for k,v in expansion(pairs[:-1]).items():
        out[k+b]=out.get(k+b,0)+v
        out[k+a]=out.get(k+a,0)-v
    return {k:v for k,v in out.items() if v}
def pencil(N,b,s,t):
    chars=(1,s,t,s*t)
    O={}
    for k in comps((N-4)//3,5):
        w=tuple(z+3*i for z,i in zip(r,k))
        if w[0]>w[1] or w[2]>w[3]:continue
        for y,_ in sheets(w,b):O[w,y]=len(O)
    rr=[];cc=[];va=[];vb=[];n=0
    for d in range(3,N-3,3):
        for k in comps((N-4-d)//3,5):
            w=tuple(z+3*i for z,i in zip(r,k))
            if w[0]>w[1] or w[2]>w[3]:continue
            tabs=sheets(w+(d,),b)
            if not tabs:continue
            maps=[]
            for h in range(5):
                v=tuple(z+d*(j==h) for j,z in enumerate(w))
                for p,ch in zip(perms,chars):
                    z=tuple(v[j] for j in p)
                    if z[0]<=z[1] and z[2]<=z[3]:
                        maps.append((p+(p[h],),ch,z,v[h]))
            for _,pairs in tabs:
                a={};c={}
                for p,ch,z,euler in maps:
                    pp=[(p[i],p[j]) for i,j in pairs]
                    if any(i==j for i,j in pp):continue
                    sg=ch*(-1)**sum(i>j for i,j in pp)
                    key=tuple(sorted((min(i,j),max(i,j)) for i,j in pp))
                    for y,v in expansion(key).items():
                        j=O.get((z,y))
                        if j is not None:
                            a[j]=a.get(j,0)+sg*v;c[j]=c.get(j,0)+sg*euler*v
                for j,u in a.items():
                    v=c[j]
                    if u or v:rr.append(j);cc.append(n);va.append(u);vb.append(v)
                n+=1
    def arr(v):return coo_matrix((np.int64(v),(rr,cc)),shape=(len(O),n)).toarray()
    return arr(va),arr(vb)

P=65521
def pivs(X):
    C=np.array(X%P,copy=True);m,n=C.shape
    I=np.arange(m);jjs=[];k=0
    for j in range(n):
        if k==m:break
        ix=np.flatnonzero(C[k:,j])
        if not ix.size:continue
        i=k+int(ix[0]);I[[k,i]]=I[[i,k]];C[[k,i]]=C[[i,k]]
        vv=C[k:,j].copy()
        if len(vv)>1:
            nz=np.flatnonzero(vv[1:])+k+1
            if len(nz):C[nz,j:]=(C[nz,j:]-(C[nz,j]*pow(int(C[k,j]),-1,P)%P)[:,None]*C[k,j:])%P
        jjs.append(j);k+=1
    return I[:k],np.array(jjs,int)
def inverse(C):
    n=len(C);D=np.column_stack([C%P,np.eye(n,dtype=np.int64)])
    for i in range(n):
        k=i+int(np.flatnonzero(D[i:,i])[0]);D[[i,k]]=D[[k,i]]
        D[i,i:]=D[i,i:]*pow(int(D[i,i]),-1,P)%P
        ix=np.flatnonzero(D[:,i]);ix=ix[ix!=i]
        D[ix,i:]=(D[ix,i:]-D[ix,i,None]*D[i,i:])%P
    return D[:,n:]
def experiment(A,B):
    # Harmonic-side Krylov certificate over F_P. U includes any redundant
    # coefficient-functional directions created by tableau projection.
    A=A.T.copy();B=B.T.copy()
    I,J=pivs(A)
    L=np.setdiff1d(np.arange(A.shape[1]),J)
    inv=inverse(A[np.ix_(I,J)])
    H=np.zeros((A.shape[1],len(L)),np.int64)
    H[L]=np.eye(len(L),dtype=np.int64);H[J]=-inv@A[np.ix_(I,L)]%P
    assert not np.any((A@H)%P)
    U=H.copy();W=H;hist=[]
    while W.shape[1]:
        Z=np.zeros_like(W);Z[J]=(-inv@(B[I,:]@W%P))%P
        if np.any((A@Z+B@W)%P):return len(J),len(L),hist,"obstruction"
        HZ=np.column_stack([U,Z]);_,cs=pivs(HZ)
        fresh=cs[cs>=U.shape[1]];hist.append(len(fresh))
        W=HZ[:,fresh];U=HZ[:,cs]
    return len(J),len(L),hist,"closed"
st=time.monotonic()
for N in (16,19):
    for t in (1,-1):
        tot=0
        for b in range(N//2+1):
            A,B=pencil(N,b,-1,t)
            R,k,h,msg=experiment(A,B);tot+=R
            print((N,b,-1,t),A.shape,"R",R,"kernel",k,"increments",h,msg,flush=True)
        print("middle rank sum",tot,"seconds",round(time.monotonic()-st,1),flush=True)
```

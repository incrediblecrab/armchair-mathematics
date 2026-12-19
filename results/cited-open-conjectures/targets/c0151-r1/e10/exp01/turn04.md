```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[k] = "1"
import time, zlib, base64
start = time.monotonic()
data_code = r'''
import itertools as it, math
from functools import lru_cache, reduce
from fractions import Fraction as F
import numpy as np, networkx as nx, scipy.sparse as ss, scipy.linalg as la
def bit(i,j):
    a,b=min(i,j),max(i,j)
    return 1<<(b*(b-1)//2+a)
def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]
@lru_cache(None)
def orders(shape):
    gs=[]; off=0
    for n,t in shape:
        q=tuple(range(off,off+n)); off+=n
        gs.append([q] if t else list(it.permutations(q)))
    return np.array([sum(q,()) for q in it.product(*gs)],dtype=np.int8)
def enumerate8():
    I,J=np.array(pairs(8)).T; bits=1<<np.arange(28)
    def canon(r):
        c=[x.bit_count() for x in r]
        while True:
            s=[(c[i],tuple(sorted(c[j] for j in range(8) if r[i]>>j&1))) for i in range(8)]
            d={v:k for k,v in enumerate(sorted(set(s)))}; new=[d[v] for v in s]
            if len(set(c))==len(d):break
            c=new
        gs=[[i for i in range(8) if new[i]==k] for k in range(len(d))]
        def twins(b):
            i=b[0]
            return all(not ((r[i]^r[j])&~((1<<i)|(1<<j))) for j in b)
        p=np.array(sum(gs,[]))[orders(tuple((len(b),twins(b)) for b in gs))]
        return int(np.min(((np.array(r)[p[:,I]]>>p[:,J])&1)@bits))
    graphs=set()
    for H in nx.graph_atlas_g():
        if len(H)!=7:continue
        r=[sum(1<<j for j in H[i]) for i in range(7)]
        tri=[(i,j,k) for i,j,k in it.combinations(range(7),3) if r[i]>>j&1 and r[j]>>k&1 and r[k]>>i&1]
        if any(r[i]&r[j]&r[k] for i,j,k in tri):continue
        forb=[sum(1<<i for i in u) for u in tri]
        for x in range(128):
            if any(x&t==t for t in forb) or any(r[i].bit_count()+(x>>i&1)<x.bit_count() for i in range(7)):continue
            graphs.add(canon([r[i]|((x>>i&1)<<7) for i in range(7)]+[x]))
    G=np.array(sorted(graphs),dtype=np.int64)
    assert len(G)==6431
    return G
def trace_rows(G):
    alpha=list(map(F,("9","30","-279/5","-135","1296/5","729/5","-1458/5")))
    C=[]; w=[]
    for k in range(2,9):
        cyc=[]
        for u in it.combinations(range(8),k):
            for p in it.permutations(u[1:]):
                if k>2 and p[0]>p[-1]:continue
                q=(u[0],)+p
                cyc.append(sum({bit(q[i-1],q[i]) for i in range(k)}))
        b=np.array(cyc); w.append(alpha[k-2]/len(b))
        C.append(np.concatenate([((g[:,None]&b)==b).sum(1) for g in np.array_split(G,64)]))
    D=math.lcm(*(v.denominator for v in w))
    slack=4*D-np.array(C).T@np.array([int(v*D) for v in w])
    nt=sum(sum(((G&bit(i,j))!=0).astype(int) for i,j in it.combinations(u,2))==1 for u in it.combinations(range(8),3))
    return slack,D,nt==0
def flags(G):
    out=[]
    for root in (0,2):
        k=(8+root)//2; h=k-root; ps=pairs(k); full=np.arange(1<<len(ps))
        canon=full.copy()
        for pp in it.permutations(range(root,k)):
            q=tuple(range(root))+pp
            canon=np.minimum(canon,sum(((full&bit(q[i],q[j]))!=0)*bit(i,j) for i,j in ps))
        ok=np.ones(len(full),bool)
        for u in it.combinations(range(k),4):
            t=sum(bit(i,j) for i,j in it.combinations(u,2)); ok&=(full&t)!=t
        blocks=(0,) if root==0 else (1,2)
        base={}; off={}; null={}; tab=np.full(len(full),-1,dtype=np.int32); width=0
        for b in blocks:
            o=ok if not root else ok&((full&1)==b-1)
            base[b]=np.unique(canon[o]); tab[o]=np.searchsorted(base[b],canon[o])
            off[b]=width; m=len(base[b]); width+=m*(m+1)//2
            fixed=() if not root else (0,b-1)
            v=np.zeros(m,dtype=np.int64)
            for word in it.product(range(3),repeat=h):
                q=fixed+word; v[tab[sum(bit(i,j) for i,j in ps if q[i]!=q[j])]]+=1
            null[b]=v
        def flag(q):
            a=tab[sum(((G&bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j) for i,j in ps)]
            assert a.min()>=0
            return a
        cols=[]
        for R in it.permutations(range(8),root):
            free=tuple(i for i in range(8) if i not in R)
            o=0 if not root else np.where(G&bit(*R),off[2],off[1]).astype(np.int32)
            subs=list(it.combinations(free,h)); lut={s:flag(R+s) for s in subs}
            for s in subs:
                i,j=lut[s],lut[tuple(i for i in free if i not in s)]
                a=np.maximum(i,j);cols.append(o+a*(a+1)//2+np.minimum(i,j))
        slots=len(cols); Z=np.stack(cols,axis=1);del cols
        rows=[]
        for ix in range(0,len(G),128):
            z=Z[ix:ix+128]; rr=np.repeat(np.arange(len(z)),slots)
            rows.append(ss.coo_matrix((np.ones(z.size,dtype=np.int32),(rr,z.ravel())),shape=(len(z),width)).tocsr())
        M=ss.vstack(rows,format="csr"); del Z
        for b in blocks:
            m=len(base[b]); out.append((base[b],null[b],M[:,off[b]:off[b]+m*(m+1)//2],slots))
    return out
'''
print("replay-data-z85:",base64.b85encode(zlib.compress(data_code.encode(),9)).decode(),flush=True)
exec(data_code)
G=enumerate8(); S,D,tight=trace_rows(G); blocks=flags(G)
print("tables ready",round(time.monotonic()-start,1),flush=True)

# A basis vector is an integer function of the whole induced flag, not an
# injective sampling prescription in the host. Center each function exactly.
basis_code=r'''
def features(b,masks,v):
    m=len(masks); out=[]; names=[]
    def add(name,z):
        z=np.asarray(z,dtype=np.int64)
        z=z*v.sum()-int(v@z)
        g=reduce(math.gcd,map(int,z),0)
        if not g:return
        z=z//g
        Z=np.array(out+[z],dtype=float)
        if np.linalg.matrix_rank(Z)==len(Z):
            names.append(name);out.append(z)
    for i,mask in enumerate(masks):
        if not b or v[i]:add("I"+str(int(mask)),masks==mask)
    if b:
        priv=(2,3,4)
        def pattern(name,edges,n):
            z=np.zeros(m,dtype=np.int64)
            for p in it.permutations(priv,n):
                q=(0,1)+p
                t=sum({bit(q[i],q[j]) for i,j in edges})
                z+=(masks&t)==t
            add(name,z)
        for name,edges,n in [
            ("P2",[(0,2),(2,1)],1),("P3",[(0,2),(2,3),(3,1)],2),
            ("P4",[(0,2),(2,3),(3,4),(4,1)],3),
            ("d0",[(0,2)],1),("d1",[(1,2)],1),("e",[(2,3)],2),
            ("T0",[(0,2),(0,3),(2,3)],2),("T1",[(1,2),(1,3),(2,3)],2),
            ("T",[(2,3),(3,4),(2,4)],3),
            ("S0",[(0,2),(0,3)],2),("S1",[(1,2),(1,3)],2),
            ("D",[(0,2),(1,3)],2)]:
            pattern(name,edges,n)
    H=np.array(out).T
    assert np.all(v@H==0)
    return H,names
def compress_block(H,M):
    i,j=np.tril_indices(H.shape[1])
    a,b=np.tril_indices(H.shape[0])
    Z=H[a[:,None],i]*H[b[:,None],j]+(i!=j)*H[a[:,None],j]*H[b[:,None],i]
    return np.asarray(M@Z)
'''
print("replay-basis-z85:",base64.b85encode(zlib.compress(basis_code.encode(),9)).decode(),flush=True)
exec(basis_code)
As=[]; exact=[]; dims=[]; names=[]; norms=[]
for b,(masks,v,M,slots) in enumerate(blocks):
    H,labs=features(b,masks,v); d=H.shape[1]; dims.append(d);names.append(labs)
    V=compress_block(H,M); exact.append(V)
    # Normalize for optimization only. Keep the unscaled integer table V.
    h=np.max(abs(H),axis=0); i,j=np.tril_indices(d)
    norm=h[i]*h[j]; norms.extend(norm)
    As.append(V/(slots*norm))
    print("basis",b,labs,flush=True)
A=np.concatenate(As,axis=1); s=S/D; p=A.shape[1]
T=A[tight]; rhs=s[tight]
rank=np.linalg.matrix_rank(T); ix=la.qr(T.T,pivoting=True)[2][:rank]
T=T[ix]; rhs=rhs[ix]
x=la.lstsq(T,rhs)[0]
print("tight equality rank",rank,"consistency",np.max(abs(A[tight]@x-s[tight])),
      "variables",p,flush=True)
assert np.max(abs(A[tight]@x-s[tight]))<1e-8
# Maximize t with Q_b-tI positive definite and all non-tight slacks >= t.
# A Newton log barrier needs no external SDP solver. Equalities are eliminated.
Z=la.block_diag(la.null_space(T),np.ones((1,1)))
L=np.column_stack((A[~tight],np.ones((sum(~tight),1))))
target=s[~tight]
spec=[]; off=0
for d in dims:
    i,j=np.tril_indices(d); n=len(i); sl=slice(off,off+n); off+=n
    spec.append((d,i,j,sl,np.where(i==j)[0],1+(i!=j).astype(int)))
def mat(x,block):
    d,i,j,sl,diag,m=block
    Q=np.zeros((d,d));Q[i,j]=x[sl];Q[j,i]=x[sl]
    return Q
def quality(x):
    return min(np.linalg.eigvalsh(mat(x,b))[0] for b in spec),np.min(target-L[:,:-1]@x)
q,r=quality(x); t=min(q,r,0)-2
w=np.r_[x,t]
# Compactness in directions unused by the ten identities.
trace=np.zeros(p+1)
for d,i,j,sl,diag,m in spec:trace[sl][diag]=1
L=np.vstack((L,trace));target=np.r_[target,max(10000.,trace@w+5000)]
def state(w,mu,derivs):
    residual=target-L@w
    if residual.min()<=0:return None
    cost=-mu*w[-1]-np.log(residual).sum()
    if derivs:
        scaled=L/residual[:,None]; grad=scaled.sum(0); grad[-1]-=mu
        Hess=scaled.T@scaled
    for b in spec:
        d,i,j,sl,diag,m=b
        Q=mat(w,b)-w[-1]*np.eye(d)
        try:chol=la.cholesky(Q,lower=True,check_finite=False)
        except la.LinAlgError:return None
        cost-=2*np.log(np.diag(chol)).sum()
        if derivs:
            V=la.cho_solve((chol,True),np.eye(d),check_finite=False)
            grad[sl]-=m*V[i,j]; grad[-1]+=np.trace(V)
            h=(V[i[:,None],i]*V[j[:,None],j]+V[i[:,None],j]*V[j[:,None],i])*(0.5*m[:,None]*m)
            Hess[sl,sl]+=h
            g=h[:,diag].sum(axis=1)
            Hess[sl,-1]-=g;Hess[-1,sl]-=g; Hess[-1,-1]+=g[diag].sum()
    return (cost,grad,Hess) if derivs else cost
best=-np.inf; witness=None
for phase in range(16):
    mu=4.**phase
    for itr in range(35):
        val,gr,hs=state(w,mu,True); g=Z.T@gr; h=Z.T@hs@Z
        try:du=la.solve(h,-g,assume_a="pos",check_finite=False)
        except la.LinAlgError:du=la.lstsq(h,-g,cond=1e-14)[0]
        dw=Z@du; slope=g@du
        if -slope<0.008:break
        step=1.
        for bt in range(55):
            w2=w+step*dw
            v2=state(w2,mu,False)
            if v2 is not None and v2<=val+0.01*step*slope:break
            step*=0.5
        else:break
        w=w2
        q=min(np.linalg.eigvalsh(mat(w,b))[0] for b in spec)
        r=np.min(target[:-1]-L[:-1,:-1]@w[:-1])
        if min(q,r)>best:best=min(q,r);witness=w[:-1].copy()
        if best>1e-5 or time.monotonic()-start>245:break
    print("phase",phase,"Newton",itr,"t",round(w[-1],8),"best certified-search margin",round(best,8),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if best>1e-5 or time.monotonic()-start>245:break
if best>1e-5:
    # Rationally repair equality columns; the remaining entries are decimal-grid rationals.
    import sympy as sp
    Aint=np.column_stack([a*(1120//b[3]) for a,b in zip(exact,blocks)])
    E=sp.Matrix(Aint[tight].tolist()); y=sp.Matrix([sp.Rational(1120*int(v),int(D)) for v in S[tight]])
    _,pivot=E.rref(); keep=list(pivot); eq=list(E.T.rref()[1])
    for prec in (10,12,14):
        grid=10**prec; q0=np.rint(witness/np.array(norms)*grid).astype(np.int64)
        Q=sp.Matrix([sp.Rational(int(a),grid) for a in q0])
        delta=E.extract(eq,keep).inv()*(y-E*Q).extract(eq,[0])
        for a,b in zip(keep,delta):Q[a]+=b
        assert E*Q==y
        den=math.lcm(*(int(a.q) for a in Q))
        num=np.array([int(a*den) for a in Q],dtype=object)
        res=S.astype(object)*1120*den-D*(Aint.astype(object)@num)
        piv=[]
        for d,i,j,sl,diag,m in spec:
            a=sp.zeros(d)
            for k,(u,vv) in enumerate(zip(i,j)):
                a[int(u),int(vv)]=a[int(vv),int(u)]=Q[sl.start+k]
            if not a.is_positive_definite:break
            _,ld=a.LDLdecomposition();piv.append(min(ld.diagonal()))
        if len(piv)!=3 or min(res)<0:continue
        print("EXACT SUCCESS: common denominator",den,"lower triangles",num.tolist())
        print("LDL minimum pivots",piv,"zero residuals",sum(res==0),"min non-tight",
              F(int(min(res[~tight])),1120*D*den))
        break
    else:print("interior found numerically but rational repair not verified")
```

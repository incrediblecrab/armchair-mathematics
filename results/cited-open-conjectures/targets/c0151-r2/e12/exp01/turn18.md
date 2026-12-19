```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import base64, json, time, zlib, hashlib
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.linalg import solve

# Regenerate the catalogue rather than trusting a supplied mask list.
def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def decode(h,n):
    a = [0]*n
    for k,(i,j) in enumerate(combinations(range(n),2)):
        if h>>k&1:
            a[i] |= 1<<j
            a[j] |= 1<<i
    return tuple(a)

def clique(a):
    w=[0]*(1<<len(a))
    for s in range(1,len(w)):
        b=s&-s; t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return w

def hard(w):
    f=len(w)-1
    return w[-1]==4 and not any((w[s]<=1 and w[f^s]<=3) or
                                 (w[s]<=2 and w[f^s]<=2) for s in range(f+1))

def canonical(a):
    n=len(a)
    twins=[sum(1<<j for j in range(n) if not ((a[i]^a[j])&~((1<<i)|(1<<j))))
           for i in range(n)]
    def visit(P):
        while True:
            new=[]
            for c in P:
                i=(c&-c).bit_length()-1
                if not c&~twins[i]:
                    new.extend(1<<v for v in vertices(c))
                else:
                    g={}
                    for v in vertices(c):
                        key=tuple((a[v]&b).bit_count() for b in P)
                        g[key]=g.get(key,0)|(1<<v)
                    new.extend(g[k] for k in sorted(g))
            if len(new)==len(P):break
            P=new
        cells=[(c.bit_count(),k,c) for k,c in enumerate(P) if c&(c-1)]
        if not cells:
            perm=[b.bit_length()-1 for b in P]
            return sum(((a[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(perm,2)))
        _,k,c=min(cells); todo=c; ans=None
        while todo:
            b=todo&-todo
            todo &= ~twins[b.bit_length()-1]
            v=visit(P[:k]+[b,c^b]+P[k+1:])
            ans=v if ans is None else min(ans,v)
        return ans
    return visit([(1<<n)-1])

def triangle(a,s):
    while s:
        b=s&-s; s^=b
        z=s&a[b.bit_length()-1]
        while z:
            b=z&-z; z^=b
            if z&a[b.bit_length()-1]:return True
    return False

def extend(parent,n):
    k=n-1; pairs=list(combinations(range(k),2)); eid={e:t for t,e in enumerate(pairs)}
    seen=set(); result=set()
    for h in parent:
        a0=decode(h,k); w=clique(a0)
        twins=[(i,j) for i,j in pairs if not ((a0[i]^a0[j])&~((1<<i)|(1<<j)))]
        fours=[s for s in range(1<<k) if s.bit_count()==4 and w[s]==4]
        edge4=[[eid[e] for e in combinations(vertices(s),2)] for s in fours]
        kill=[sum(1<<t for t,es in enumerate(edge4) if e in es) for e in range(len(pairs))]
        for S in range(1<<k):
            deg=S.bit_count()
            if 4*deg>3*n or any(S>>j&1 and not S>>i&1 for i,j in twins):continue
            if any(a0[i].bit_count()+((S>>i)&1)<deg or
                   (not S>>i&1 and w[a0[i]&S]<3) for i in range(k)):continue
            a=[v|(((S>>i)&1)<<k) for i,v in enumerate(a0)]+[S]
            def visit(alive,frozen):
                if alive:
                    t=(alive&-alive).bit_length()-1
                    for e in edge4[t]:
                        i,j=pairs[e]
                        if not frozen>>e&1 and min(a[i].bit_count(),a[j].bit_count())>deg:
                            a[i]^=1<<j; a[j]^=1<<i
                            visit(alive&~kill[e],frozen)
                            a[i]^=1<<j; a[j]^=1<<i
                        frozen |= 1<<e
                    return
                key=tuple(a)
                if key in seen:return
                if any(not triangle(a,a[i]&a[j]) for i in range(n)
                       for j in range(i) if not a[i]>>j&1):return
                seen.add(key);result.add(canonical(key))
            visit(sum(1<<t for t,s in enumerate(fours) if s&S==s),0)
    return result

# For synthesis, retain a neighborhood S of type j iff it obstructs
# putting j on either side of every possible parent budget partition.
def neighborhoods(A):
    n=len(A); ids=np.arange(1<<n); w=np.array(clique(A)); full=len(ids)-1
    cols=[]
    for j in range(n):
        S=ids[(ids&A[j])==ids]; other=full^(1<<j)
        for p,q in ((1,3),(2,2),(3,1)):
            L=ids[((ids&other)==ids)&(w<=p)&(w[ids^other]<=q)]
            if len(L):S=S[np.all(w[S[:,None]&L[None,:]]>=p,axis=1)]
        cols.append(S)
    return cols

def synth(A,C):
    n=len(A); I=np.eye(n,dtype=np.int64)
    E=np.array([[(v>>j)&1 for j in range(n)] for v in A],np.int64)
    owner=np.repeat(np.arange(n),list(map(len,C)))
    r=(np.concatenate(C)[:,None]>>np.arange(n))&1
    diff=r-E[owner]; active=np.flatnonzero(np.any(diff!=0,axis=0))
    atoms=np.c_[I[owner],diff[:,active]]
    m=atoms.shape[1]; ix,jx=np.triu_indices(m); f=1+(ix!=jx).astype(int); d=len(f)
    L=np.c_[I,np.zeros((n,len(active)),np.int64)]; N=np.c_[E,I[:,active]]
    Y=N[:,:,None]*N[:,None,:]
    Z=L[:,:,None]*N[:,None,:]+N[:,:,None]*L[:,None,:]
    P=np.column_stack([1-4*I[owner]]+
        [16*(b-a)**2*r-9*b*b*I[owner]-9*b*(b-2*a) for a,b in ((0,1),(1,8),(1,4))])
    scale=np.array([1<<(int(z)-1).bit_length() for z in np.max(abs(P),axis=0)])
    B=np.c_[-(Y[:-1]-Y[-1])[:,ix,jx].T,-.5*Z[:,ix,jx].T]
    c0=Y[-1,ix,jx]; z0=d+n-1; end=z0+n; nv=end+P.shape[1]+1
    G=np.zeros((len(r),nv)); G[:,:d]=-atoms[:,ix]*atoms[:,jx]*f
    G[np.arange(len(r)),z0+owner]=.75
    G[:,end:-1]=-P/scale;G[:,-1]=1.
    def unpack(v):
        M=np.empty((m,m),dtype=v.dtype);M[ix,jx]=M[jx,ix]=v
        return M
    def propose(v):
        for power in (11,14,17,21,25,30):
            K=1<<power
            if max(abs(v[:-1]))*K>2**46:continue
            y=np.rint(v[d:z0]*K).astype(np.int64);y=np.r_[y,K-int(y.sum())]
            z=np.maximum(0,np.rint(v[z0:end]*K)).astype(np.int64)
            lam=np.maximum(0,np.rint(v[end:-1]*K/scale)).astype(np.int64)
            H=unpack(np.rint(v[:d]*K).astype(np.int64))
            M2=2*np.tensordot(y,Y,1)+np.tensordot(z,Z,1)
            offset=max(0,int(np.ceil(max(-np.linalg.eigvalsh(H)[0],
                                           -.5*np.linalg.eigvalsh(2*H-M2)[0])))+1)
            H=H+offset*np.eye(m,dtype=np.int64)
            cc=16*(np.sum((atoms@H)*atoms,axis=1)+P@lam)-12*z[owner]-9*K
            if max(cc)<0:
                return dict(K=K,y=y.tolist(),z=z.tolist(),p=lam.tolist(),
                            H=H[ix,jx].tolist(),a=active.tolist())
    v=np.zeros(nv);v[d:z0]=1/n;v[z0:end]=.03;v[end:-1]=.004
    M0=unpack(c0-B@v[d:end]);v[:d]=(np.eye(m)*(2+np.max(np.sum(abs(M0),axis=1))))[ix,jx]
    v[-1]=2-min(G@v)
    def objective(v,mu,deriv):
        slack=G@v;t=v[z0:-1]
        if min(slack)<=0 or min(t)<=0:return None
        h0=unpack(v[:d]);h1=unpack(v[:d]+B@v[d:end]-c0)
        try:chol=[np.linalg.cholesky(h) for h in (h0,h1)]
        except np.linalg.LinAlgError:return None
        obj=v[-1]-mu*(np.log(slack).sum()+np.log(t).sum()+sum(2*np.log(c.diagonal()).sum() for c in chol))
        if not deriv:return obj
        gx=G/slack[:,None];g=-gx.sum(0);g[z0:-1]-=1/t
        H=gx.T@gx;zr=np.arange(z0,nv-1);H[zr,zr]+=1/t**2
        for k,h in enumerate((h0,h1)):
            iv=np.linalg.inv(h);grad=-iv[ix,jx]*f
            hh=(iv[ix[:,None],ix]*iv[jx[:,None],jx]+iv[ix[:,None],jx]*iv[jx[:,None],ix])*(f[:,None]*f)/2
            g[:d]+=grad;H[:d,:d]+=hh
            if k:
                g[d:end]+=B.T@grad
                tmp=hh@B;H[:d,d:end]+=tmp;H[d:end,:d]+=tmp.T;H[d:end,d:end]+=B.T@tmp
        g*=mu;g[-1]+=1
        return obj,g,mu*H
    for mu in (.015,.0018,.00022,.000027,.0000032,.00000038,.000000045,5e-9):
        for _ in range(32):
            obj,g,H=objective(v,mu,True)
            if v[-1]<.562499:
                p=propose(v)
                if p is not None:return p
            ds=np.sqrt(np.maximum(H.diagonal(),1e-20))
            R=H/ds[:,None]/ds; R=(R+R.T)/2
            direction=-solve(R+np.eye(nv)*1e-11,g/ds,assume_a="pos",check_finite=False)/ds
            change=float(g@direction)
            if -change<.06*mu:break
            t=1.
            for _ in range(52):
                u=v+t*direction;value=objective(u,mu,False)
                if value is not None and value<=obj+.02*t*change:v=u;break
                t*=.5
            else:break
    return propose(v)

# Independent verifier. It uses no numerical eigensolver or tolerance.
# It reconstructs the allowed columns by testing the star-deleted graph,
# not by trusting the synthesis column list. It changes coordinates back
# to uncentered neighborhoods before checking either matrix inequality.
def positive_definite(M):
    b=[[int(z) for z in row] for row in M];last=1
    assert b==list(map(list,zip(*b)))
    for i in range(len(b)):
        piv=b[i][i]
        assert piv>0
        for j in range(i+1,len(b)):
            for k in range(j,len(b)):
                b[j][k],rem=divmod(piv*b[j][k]-b[i][j]*b[i][k],last)
                assert rem==0
        last=piv

def replay(n,h,p):
    A=decode(h,n);E=np.array([[(v>>j)&1 for j in range(n)] for v in A],dtype=object)
    K=p["K"]; y=np.array(p["y"],object);z=np.array(p["z"],object);la=np.array(p["p"],object)
    active=p["a"];m=n+len(active);I=np.eye(n,dtype=object)
    assert K>0 and sum(y)==K and min(z)>=0 and min(la)>=0
    H=np.zeros((m,m),object);ix,jx=np.triu_indices(m)
    H[ix,jx]=H[jx,ix]=p["H"]
    R=np.eye(m,dtype=object)
    R[n:,:n]=-E[active,:]
    H=R.T@H@R
    L=np.eye(m,dtype=object)[:n];N=np.concatenate((E,I[:,active]),axis=1)@R
    M2=2*N.T@(y[:,None]*N)+L.T@(z[:,None]*N)+N.T@(z[:,None]*L)
    positive_definite(H);positive_definite(2*H-M2)
    ids=np.arange(1<<n);full=(1<<n)-1
    w0=np.array(clique(A))
    mx=None;tested=0;skipped=0
    for j in range(n):
        no=ids&~(1<<j); has=(ids>>j)&1
        for s in range(1<<n):
            if s&~A[j]:continue
            w=np.maximum(w0[no],has*(1+w0[no&s]))
            if not (w[-1]==4 and not np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))):
                skipped+=1;continue
            r=np.array([(s>>i)&1 for i in range(n)],object)
            b=np.r_[I[j],r[active]]
            assert list(L@b)==list(I[j]) and list(N@b)==list(r)
            P=np.concatenate([1-4*I[j]]+
                [16*(v-u)**2*r-9*v*v*I[j]-9*v*(v-2*u) for u,v in ((0,1),(1,8),(1,4))])
            c=int(16*(b@H@b+P@la)-12*z[j]-9*K)
            assert c<0
            tested+=1;mx=c if mx is None else max(mx,c)
    assert mx is not None
    return Fraction(mx,16*K),tested,skipped

t0=time.monotonic(); parents={63}; cases=[]
for n in range(5,12):
    parents=extend(parents,n)
    hardlist=sorted(h for h in parents if hard(clique(decode(h,n))))
    cases.extend((n,h) for h in hardlist)
    print("regenerated order/saturated/hard",n,len(parents),len(hardlist),flush=True)

proofs={};stats={};missing=[]
for n,h in cases:
    A=decode(h,n);p=synth(A,neighborhoods(A))
    if p is None:
        missing.append((n,hex(h)));continue
    key=f"{n}:{h:x}"
    stats[key]=replay(n,h,p);proofs[key]=p
assert len(cases)==90
for n in (9,10,11):
    vals=[r for k,r in stats.items() if k.startswith(f"{n}:")]
    print("order/certificates/retained star columns/structurally discharged columns/"
          "weakest verified stationary contradiction",n,len(vals),sum(z[1] for z in vals),
          sum(z[2] for z in vals),max((z[0] for z in vals),default=None))
print("missing",missing,"elapsed",round(time.monotonic()-t0,1),flush=True)
raw=json.dumps(proofs,sort_keys=True,separators=(",",":")).encode()
archive=zlib.compress(raw,9)
print("regenerable unified bundle: uncompressed bytes, compressed bytes, SHA256 of uncompressed JSON",
      len(raw),len(archive),hashlib.sha256(raw).hexdigest())
if stats:
    key=max(stats,key=lambda k:stats[k][0])
    single=json.dumps(proofs[key],sort_keys=True,separators=(",",":")).encode()
    print("full robust certificate for weakest margin",key,stats[key],
          "zlib+base85",base64.b85encode(zlib.compress(single,9)).decode(),flush=True)
```

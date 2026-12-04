```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, time, json, zlib, base64, hashlib
import numpy as np
import networkx as nx
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog, minimize

# A distance-matrix cut for the same stationarity + rewiring experiment.
# H_ij=(S_+)_ij/sqrt(w_i*w_j); X_ij=w_i*w_j*H_ij^2/p.
# X is PSD, X1=w, hence X-ww' is PSD. For ANY squared Euclidean
# distance matrix D this gives <D,X> <= <D,ww'>.
# If b_i>=0 and T_i is legal, let
#   g_ij = sym[(b_i+c_i)A_ij - c_i sign_i 1_{j in T_i}], c_i>=0.
# Rewiring and stationarity give sum w_i w_j H_ij g_ij >= p b'w.
# Weighted Cauchy and AM-GM imply, at a crossing,
#   sum w_i w_j (D_ij + g_ij^2/D_ij - 2(b_i+b_j)/3) > 0.
# g_ii=0. For optional edges maximize g^2 over both possibilities.
# Unlike a uniform vector-chromatic bound, the distances and b_i vary.
# The cuts apply after summing arbitrary actual vertices in completion
# classes; the actual graph need not respect any class internally.

reps=[6571249433008,8778810904320,4346439257856,28531442498304,
      6575523036033,15392390626048,17041120524384,14282728009504,
      17591932671648,4385010472608,4387267024468,7683544307360,
      8770271172256,8774532585120,8778793997984,8778802699936,
      8783055410848,17441643420320,27442550840992,27442616925344,
      27442651265696,27993484775180,28548622101248,35119720213248]

def graph(g):
    a=[sum(((g>>(max(i,j)*(max(i,j)-1)//2+min(i,j)))&1)<<j
           for j in range(10) if j!=i) for i in range(10)]
    r=[a.index(v) for v in dict.fromkeys(a)]
    return np.array([[(a[i]>>j)&1 for j in r] for i in r],dtype=np.int64)

def run(gid,deadline,control=False):
    A=graph(gid); n=len(A); e=np.eye(n,dtype=np.int64); one=np.ones(n,dtype=np.int64)
    J=np.outer(one,one); G=nx.from_numpy_array(A)
    aut=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    bits=np.array([[(t>>i)&1 for i in range(n)] for t in range(1<<n)])
    ind=[t for t,z in enumerate(bits) if z@A@z==0]
    two={x|y for x in ind for y in ind}
    thr={x|y for x in ind for y in two}
    assert any((((1<<n)-1)^t) in thr for t in ind)
    tris=[sum(1<<i for i in q) for q in itertools.combinations(range(n),3)
          if all(A[i,j] for i,j in itertools.combinations(q,2))]
    tf=[t for t in range(1<<n) if all(t&m!=m for m in tris)]
    legal=[np.array([t for t in tf if not t&1<<i]) for i in range(n)]
    common=[]; desc=[]; strict=[]; keys=set()
    def store(B,tag,s=True):
        B=B+B.T
        g=int(np.gcd.reduce(abs(B).ravel())) or 1
        B=B//g;key=(B.tobytes(),s)
        if key not in keys:
            common.append(B);desc.append(tag);strict.append(int(s));keys.add(key)
    lin=[x for x in e]
    for t in ind[1:]:
        z=bits[t]
        if all((t|1<<j) not in ind for j in range(n) if not t&1<<j):
            lin.append(one-3*z)
        for k in (0,2,4):
            store(9*(12-k)**2*z[:,None]*A-4*(144*np.outer(z,one)-k*k*J),["flux",t,k])
    for i in range(n):
        for k in (0,2,4):
            lin.append(9*(12-k)**2*A[i]-4*((144-24*k)*one+144*e[i]))
    for j,l in enumerate(lin):
        for u in lin[:j+1]:store(np.outer(u,l),["product",u.tolist(),l.tolist()])
    store(27*A-16*J,["density"])
    for c,col in ((1,set(ind)),(2,two),(3,thr)):
        for t in sorted(col):
            if all((t|1<<i) not in col for i in range(n) if not t&1<<i):
                store(9*A*(c-np.outer(bits[t],bits[t]))-4*c*J,["interlace",c,t])
    for z in [one]+[one-i for i in e]:store(np.outer(z,z)*(2-3*A),["MS",z.tolist()],False)

    # Rational b=a/32, c=h/32, Z=z/32. Append distinct coordinates
    # (2I)/32 so no two class vectors coincide. Upper round each rational
    # coefficient separately. Every operation in the emitted row is integer.
    def distance(z,a,h,t,sg):
        assert min(a)>=0 and max(a)>0 and min(h)>=0
        assert all(t[i] in legal[i] for i in range(n))
        diff=z[:,None,:]-z[None,:,:]
        d=np.sum(diff*diff,axis=2)+8*(J-e)
        negative=(h*sg)[:,None]*bits[t]; neg=negative+negative.T
        B=np.zeros((n,n),dtype=np.int64);L=30000
        for i in range(n):
            for j in range(i,n):
                dij=int(d[i,j]); aa=int(a[i]+a[j])
                u=-int(neg[i,j]); v=u+aa+int(h[i]+h[j])
                m=max(u*u,v*v) if A[i,j] else u*u
                if dij:
                    # D=dij/1024, g=(u or v)/64, 2(b_i+b_j)/3=aa/48.
                    num=3*dij*dij+768*m-64*aa*dij
                    den=3072*dij
                else:
                    assert m==0
                    num=-aa;den=48
                B[i,j]=B[j,i]=-((-L*num)//den)
        if control:assert int(one@B@one)>=0
        store(B,["distance",z.tolist(),a.tolist(),h.tolist(),t.tolist(),sg.tolist()])
    zero=np.zeros(n,dtype=np.int64)
    if control:
        assert n==3 and A.sum()==6
        rng=np.random.default_rng(814)
        for j in range(200):
            distance(rng.integers(-32,33,(n,3)),rng.integers(1,65,n),
                     rng.integers(0,40,n),np.array([rng.choice(S) for S in legal]),
                     rng.choice([-1,1],n))
        print("balanced triangle: 200 rational distance/rewiring controls passed",flush=True)
        return
    def generate(U):
        w=U.sum(axis=1)
        z=np.eye(n)*.7;a=one.astype(float);h=np.zeros(n);t=zero.copy();sg=one.copy()
        for turn in range(2):
            T=bits[t]; signed=sg[:,None]*T
            def objective(y):
                z=y[:n*n].reshape(n,n);a=y[n*n:-n];h=y[-n:]
                diff=z[:,None,:]-z[None,:,:]
                d=np.sum(diff*diff,axis=2)+(8/1024)*(J-e)+e
                neg=h[:,None]*signed
                u=-(neg+neg.T)/2
                edge=(a+h)[:,None]+(a+h)[None,:]
                v=u+edge/2
                delta=v*v-u*u
                soft=np.sqrt(delta*delta+1e-12)
                on=A*(1+delta/soft)/2
                m=u*u+A*(delta+soft)/2
                U0=U*(J-e)
                val=np.sum(U0*(d+m/d))-4*w@a/3
                W=U0*(1-m/(d*d))
                gz=4*(W.sum(axis=1)[:,None]*z-W@z)
                ev=2*U0*on*v/d
                ga=ev.sum(axis=1)-4*w/3
                gh=ev.sum(axis=1)-(2*U0*(u+on*(v-u))*signed/d).sum(axis=1)
                return val,np.r_[gz.ravel(),ga,gh]
            r=minimize(objective,np.r_[z.ravel(),a,h],jac=True,method="L-BFGS-B",
                    bounds=[(-3,3)]*(n*n)+[(.015625,4)]*n+[(0,4)]*n,
                    options={"maxiter":115,"ftol":1e-13})
            z=r.x[:n*n].reshape(n,n);a=r.x[n*n:-n];h=r.x[-n:]
            ai=np.maximum(1,np.rint(32*a).astype(int))
            distance(np.rint(32*z).astype(int),ai,np.rint(32*h).astype(int),t,sg)
            if turn==0:
                diff=z[:,None,:]-z[None,:,:]
                d=np.sum(diff*diff,axis=2)+(8/1024)*(J-e)+e
                score=U*A*(a[:,None]+a[None,:])/(2*d)
                for i,S in enumerate(legal):
                    k=np.argmax(bits[S]@score[i]);t[i]=S[k]
    generate(J/n**2)
    proofs=[];failed=[]
    def solve(top,until):
        autos=[g for g in aut if top<0 or g[top]==top]
        orbit=np.full((n,n),-1,dtype=int);r0=0
        for i in range(n):
            for j in range(n):
                if orbit[i,j]>=0:continue
                for g in autos:orbit[g[i],g[j]]=orbit[g[j],g[i]]=r0
                r0+=1
        proj=np.eye(r0,dtype=np.int64)[orbit].reshape(n*n,-1)
        ext=[]; etag=[]
        if top>=0:
            dif=[e[top]-e[i] for i in range(n) if i!=top]
            for j,v in enumerate(dif):
                for l in lin+dif[:j+1]:
                    b=np.outer(l,v);ext.append(b+b.T);etag.append(["order",l.tolist(),v.tolist()])
        for step in range(18):
            mats=common+ext
            H=np.array(mats).reshape(-1,n*n)@proj
            gcd=np.maximum(1,np.gcd.reduce(abs(H),axis=1));H=H//gcd[:,None]
            ss=np.array(strict+[0]*len(ext))
            # Drop identical orbit rows; retain the strict copy if available.
            _,inx=np.unique(np.column_stack([H,ss]),axis=0,return_index=True)
            inx=np.sort(inx);H=H[inx];ss=ss[inx]
            sc=np.maximum(1,abs(H).max(axis=1)); hs=H/sc[:,None]
            goal=np.r_[np.zeros(r0,dtype=int),1]
            alt=linprog(np.ones(len(H)),A_eq=np.vstack([hs.T,ss]),b_eq=goal,
                        bounds=(0,None),method="highs")
            if alt.success:
                nz=np.flatnonzero(alt.x>1e-10)
                m=np.vstack([H[nz].T,ss[nz]])
                _,_,pv=qr(m.T/np.maximum(1,abs(m.T).max(axis=1))[:,None],
                          pivoting=True,mode="economic")
                try:
                    k=pv[:len(nz)];K=sp.Matrix(m[k].tolist()).to_DM().to_field()
                    b=sp.Matrix(goal[k].tolist()).to_DM().convert_to(K.domain)
                    sol=K.lu_solve(b).to_Matrix()
                    d=math.lcm(*(int(v.q) for v in sol));y=[int(v*d) for v in sol]
                    if min(y)>=0 and all(sum(v*int(a) for v,a in zip(y,row))==d*int(z)
                                         for row,z in zip(m,goal)):
                        tags=desc+etag
                        proofs.append([top,d,[[tags[inx[j]],v] for j,v in zip(nz,y) if v]])
                        return True
                except (ValueError,ZeroDivisionError,sp.polys.matrices.exceptions.DMError):
                    pass
            lp=linprog(np.r_[np.zeros(r0),-1],A_ub=np.column_stack([-hs,ss]),
                       b_ub=np.zeros(len(H)),A_eq=[np.r_[J.ravel()@proj,0]],b_eq=[1],
                       bounds=[(0,1)]*r0+[(-1,1)],method="highs")
            if not lp.success:return False
            U=lp.x[:-1][orbit]; before=len(common)
            es,vs=np.linalg.eigh(U)
            for v in vs[:,es< -1e-9].T:
                z=np.rint(48*v/max(abs(v))).astype(int)
                store(np.outer(z,z),["PSD",z.tolist()],False)
            generate(U)
            if time.monotonic()>until or len(common)==before:break
        return False

    if not solve(-1,min(deadline,time.monotonic()+2)):
        tops=[i for i in range(n) if i==min(g[i] for g in aut)]
        for k,i in enumerate(tops):
            if time.monotonic()>=deadline:
                failed+=tops[k:];break
            if not solve(i,min(deadline,time.monotonic()+2.1)):failed.append(i)
    print(gid,"quotient",n,"certified branches",[(t,len(c)) for t,d,c in proofs],
          "open heaviest-class orbits",failed,flush=True)
    return [gid,failed,proofs]

# Ten-cell completion K_(4,3,3) reduces to the balanced triangle control.
part=[0]*4+[1]*3+[2]*3
ctl=sum(int(part[i]!=part[j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
run(ctl,0,True)
end=time.monotonic()+244;archive=[]
for gid in reps:
    if time.monotonic()>end-4:break
    archive.append(run(gid,min(end,time.monotonic()+11)))
done=[g for g,b,p in archive if not b and p]
print("fully excluded quotient representatives",done,"processed",len(archive),flush=True)
full=[a for a in archive if a[0] in done]
if full:
    raw=zlib.compress(json.dumps(full,separators=(",",":"),default=int).encode(),9)
    print("full certificate bytes",len(raw),"sha256",hashlib.sha256(raw).hexdigest())
    if len(raw)<14000:print("certificate-zlib-base85",base64.b85encode(raw).decode())
```

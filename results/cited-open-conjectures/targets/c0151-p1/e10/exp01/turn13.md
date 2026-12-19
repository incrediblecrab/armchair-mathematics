```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools, math, time, json, zlib, base64, hashlib
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog, minimize
from scipy.linalg import qr
from collections import Counter

ids=list(map(int,"""2184904627632 4346439257856 4385001876236 4385010472608 4385023114113 4387267024468 6558396442272 6571249433008 6575523036033 7126317914032 7677177229088 7683544307360 8211434748817 8761731442096 8761731698432 8761731702272 8770271172256 8774532585120 8778793997984 8778802699936 8778810900416 8778810904320 8778811406400 8778812076800 8778844994560 8778845249536 8778845503488 8783055410848 8787333730048 8787334902528 8791595644992 8795621685312 10956301846840 13185314682944 14282728009504 15341454872320 15354339914496 15388632544000 15390778846976 15392390626048 16440932425216 16490290969152 16492186794056 17029310233472 17041120022304 17041120024224 17041120524384 17441643420320 17454243361537 17591932671648 17591949577984 17591950080064 17591950750464 17591983923200 17591984177152 19735357797120 19750397605296 20843458427456 20878771271572 21942970923904 21947248930816 21964428926976 23036054259120 24163452055552 24163452182528 24167629709824 24167755395840 25260823902984 25260836485512 27442550840992 27442616925344 27442651265696 27993484775180 27996605851296 27996668162816 28531366817536 28531442498304 28546449142496 28546449205984 28546486977968 28548496478720 28548563333632 28548563524096 28548622101248 28548622323456 28548630045184 28548630172160 28548630616576 28548630680064 29626583478016 31829834590080 35119720213248 35119728808448 35119787782912 35119916596096 35123499071489 35124040425472 35124106167296 35124182675456 35124190928896 35132714778624 35132731293696 35132764323840""".split()))
def quotient(g):
    a=tuple(sum(((g>>(max(i,j)*(max(i,j)-1)//2+min(i,j)))&1)<<j
                for j in range(10) if j!=i) for i in range(10))
    reps=[a.index(v) for v in dict.fromkeys(a)]
    return nx.from_numpy_array(np.array([[(a[i]>>j)&1 for j in reps] for i in reps]))
groups=[]
for g in ids:
    G=quotient(g)
    hit=next((v for H,v in groups if len(H)==len(G) and
              H.number_of_edges()==G.number_of_edges() and nx.is_isomorphic(G,H)),None)
    if hit is None:groups.append((G,[g]))
    else:hit.append(g)
groups.sort(key=lambda grp:(len(grp[0]),grp[1][0]))
print("completion quotient classes",[(len(G),len(v),v[0]) for G,v in groups],flush=True)

# Work on orbits of ordered pairs in the quadratic moment lift.
# No restriction on weights: average the *lift*, not the weight vector.
# Every row below is strictly positive at a full-support stationary
# crossing, except PSD and Motzkin-Straus rows, which are nonnegative.
def test(G,ids,deadline):
    n=len(G);A=nx.to_numpy_array(G,dtype=np.int64)
    one=np.ones(n,dtype=np.int64);J=np.outer(one,one);eye=np.eye(n,dtype=np.int64)
    autos=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    orbs=[]; seen=set()
    for i in range(n):
        for j in range(i,n):
            if (i,j) in seen:continue
            orb=sorted({(h[u],h[v]) for h in autos for u,v in ((i,j),(j,i))})
            orbs.append(orb);seen.update(orb)
    orbit=np.zeros((n,n),dtype=int)
    for k,orb in enumerate(orbs):
        for i,j in orb:orbit[i,j]=k
    proj=np.eye(len(orbs),dtype=np.int64)[orbit].reshape(n*n,-1)
    def pack(B):return B.reshape(-1)@proj
    library=[];rows=[];strict=[]; keys=set()
    def add(B,tag,s=True):
        a=pack(B); scale=int(np.gcd.reduce(abs(a))) or 1
        a//=scale;key=(a.tobytes(),s)
        if key in keys:return
        keys.add(key);rows.append(a);strict.append(int(s));library.append(tag)
    bits=np.array([[(t>>i)&1 for i in range(n)] for t in range(1<<n)])
    ind=[t for t,z in enumerate(bits) if z@A@z==0]
    two={a|b for a in ind for b in ind}
    thr={a|b for a in ind for b in two}
    assert any((((1<<n)-1)^t) in thr for t in ind)
    tris=list(q for q in itertools.combinations(range(n),3)
              if all(A[i,j] for i,j in itertools.combinations(q,2)))
    tm=[sum(1<<i for i in q) for q in tris]
    tf=[t for t in range(1<<n) if all(t&m!=m for m in tm)]
    legal=[np.array([t for t in tf if not t&1<<i]) for i in range(n)]
    # Independent class aggregate d_C >= p/(1-w_class), by independent flux.
    lin=[(list(map(int,e)),e) for e in eye]
    for t in ind[1:]:
        z=bits[t]
        if all((t|1<<j) not in ind for j in range(n) if not t&1<<j):
            l=one-3*z;lin.append((l.tolist(),l))
        for k in (0,1,2,3,4):
            add(9*(12-k)**2*z[:,None]*A-4*(144*np.outer(z,one)-k*k*J),["flux",t,k])
    for i in range(n):
        for k in (0,2,4):
            l=9*(12-k)**2*A[i]-4*((144-24*k)*one+144*eye[i])
            lin.append((l.tolist(),l))
    for j,(tj,v) in enumerate(lin):
        for ti,u in lin[:j+1]:add(np.outer(u,v),["product",ti,tj])
    add(27*A-16*J,["density"])
    for c,col in ((1,set(ind)),(2,two),(3,thr)):
        for t in sorted(col):
            if all((t|1<<j) not in col for j in range(n) if not t&1<<j):
                add(9*A*(c-np.outer(bits[t],bits[t]))-4*c*J,["interlace",c,t])
    def tur(z):add(np.outer(z,z)*(2-3*A),["MS",z.tolist()],False)
    tur(one)
    for e in eye:tur(one-e)
    # Row Gram at d_i=a_i/16, b_i=b_i/16. T_i is legal in the
    # completion. Apply the actual-graph row bound separately to each
    # member of its completion class; only then sum and take maxima.
    def witness(Z,a,b,t,sg):
        Z=np.asarray(Z,dtype=np.int64); C=Z@Z.T-16*(b*sg)[:,None]*bits[t]
        e=(16*(a+b))[:,None]
        h=(256//a)[:,None]*(C*C+A*np.maximum(0,e*(2*C+e)))
        add(9*h-4*65536*np.outer(a,one),
            ["Gram",Z.tolist(),a.tolist(),b.tolist(),t.tolist(),sg.tolist()])
    zeros=np.zeros(n,dtype=int)
    def generate(U,deep=True):
        w=U.sum(axis=1);s=np.sqrt(np.maximum(w,1e-5))
        e,v=np.linalg.eigh(s[:,None]*A*s)
        Z=(v*np.sqrt(np.maximum(-e,0)))/s[:,None]+.001*np.eye(n)
        d=one.copy().astype(float);b=zeros.copy().astype(float);t=zeros.copy();sg=one.copy()
        witness(np.rint(16*Z),16*one,zeros,t,sg)
        for turn in range(2 if deep else 1):
            T=bits[t]
            def fun(x):
                Z=x[:n*n].reshape(n,n);d=x[n*n:-n];b=x[-n:]
                C=Z@Z.T-(b*sg)[:,None]*T; E=(d+b)[:,None];inv=1/d[:,None]
                de=E*(2*C+E); ab=np.sqrt(de*de+1e-8)
                on=A*(1+de/ab)/2
                Y=U*(C+on*E)*inv;tail=U*(C*C+A*(de+ab)/2)*inv
                g=2*np.sum(U*on*(C+E)*inv,axis=1)
                return tail.sum()-4*w@d/9,np.r_[(2*(Y+Y.T)@Z).ravel(),
                           g-tail.sum(axis=1)/d-4*w/9,g-2*(Y*(sg[:,None]*T)).sum(axis=1)]
            y=minimize(fun,np.r_[Z.ravel(),d,b],jac=True,method="L-BFGS-B",
                bounds=[(-3,3)]*(n*n)+[(1/16,8)]*n+[(0,8)]*n,
                options={"maxiter":85}).x
            d=y[n*n:-n];a=2**np.clip(np.rint(np.log2(d)+4).astype(int),0,8)
            b0=np.clip(np.rint(16*y[-n:]),0,256).astype(int);d=a/16;b=b0/16
            def oz(z):
                f,g=fun(np.r_[z,d,b]);return f,g[:n*n]
            Z=minimize(oz,y[:n*n],jac=True,method="L-BFGS-B",
                       bounds=[(-3,3)]*(n*n),options={"maxiter":45}).x.reshape(n,n)
            witness(np.rint(16*Z),a,b0,t,sg)
            if turn==0 and deep:
                C=Z@Z.T;Y=U*(C/d[:,None]+A*(2*C+d[:,None]>=0))
                for i,S in enumerate(legal):
                    v=bits[S]@Y[i];k=np.argmax(abs(v));t[i]=S[k]
                    sg[i]=1 if v[k]>=0 else -1
    # Anchor rows are exactly tight at a balanced tripartite support
    # consistent with the anchor. Distinct from a rounded eigensystem.
    for q in tris:
        nb=A[:,q];good=nb.sum(axis=1)==2;bad=np.flatnonzero(~good)
        Z=np.zeros((n,3),dtype=int); Z[good]=2-3*nb[good]
        for x,y in [(0,0),(-1,0),(0,-1),(1,-1),(1,0),(0,1),(-1,1)]:
            Z[bad]=[x,y,-x-y];C=Z@Z.T;D=9
            add(9*(C*C+A*np.maximum(0,D*(2*C+D)))-4*D*D*J,["anchor",q,x,y])
    generate(J/n**2)
    for step in range(24):
        H=np.array(rows);sc=np.maximum(1,abs(H).max(axis=1));ss=np.array(strict)
        # Normalize the conic alternative by requiring a positive multiplier
        # on at least one strictly positive polynomial.
        alt=np.vstack([(H/sc[:,None]).T,ss])
        goal=np.r_[np.zeros(len(orbs),dtype=int),1]
        r=linprog(np.ones(len(H)),A_eq=alt,b_eq=goal,bounds=(0,None),method="highs")
        if r.success:
            nz=np.flatnonzero(r.x>1e-10)
            # Undo discovery scaling. Any positive last coordinate works:
            # use 1, not the numerical scales, for exact normalization.
            mat=np.vstack([H[nz].T,ss[nz]])
            _,_,pv=qr(mat.T/np.maximum(1,abs(mat.T).max(axis=1))[:,None],
                      pivoting=True,mode="economic")
            try:
                piv=pv[:len(nz)]
                K=sp.Matrix(mat[piv].tolist()).to_DM().to_field()
                rhs=sp.Matrix(goal[piv].tolist()).to_DM().convert_to(K.domain)
                sol=K.lu_solve(rhs).to_Matrix()
                den=math.lcm(*(int(v.q) for v in sol));y=[int(v*den) for v in sol]
                ok=min(y)>=0 and all(sum(v*int(a) for v,a in zip(y,row))==den*int(g)
                                     for row,g in zip(mat,goal))
                if ok:
                    cert=[(library[k],a) for k,a in zip(nz,y) if a]
                    return "cert",step,[ids[0],den,cert]
            except (ValueError,ZeroDivisionError,sp.polys.matrices.exceptions.DMError):
                pass
        h=linprog(np.r_[np.zeros(len(orbs)),-1.],
                 A_ub=np.column_stack([-H/sc[:,None],ss]),b_ub=np.zeros(len(H)),
                 A_eq=[np.r_[pack(J),0]],b_eq=[1],bounds=[(0,1)]*len(orbs)+[(-1,1)],
                 method="highs")
        if not h.success:return "unknown",step,None
        U=h.x[:-1][orbit];before=len(rows)
        es,vs=np.linalg.eigh(U)
        for v in vs[:,es< -1e-9].T:
            z=np.rint(40*v/max(abs(v))).astype(int)
            add(np.outer(z,z),["PSD",z.tolist()],False)
        generate(U)
        if before==len(rows) or time.monotonic()>deadline:break
    return "open",step,np.rint(1000*U.sum(axis=1)).astype(int).tolist()

end=time.monotonic()+252; archive=[];opened=[];done=[]
for G,v in groups:
    if time.monotonic()>end-5:break
    typ,step,data=test(G,v,min(end,time.monotonic()+6.5))
    print(v[0],"quotient order",len(G),"completion count",len(v),typ,step,
          ("multipliers "+str(len(data[2]))) if typ=="cert" else data,flush=True)
    if typ=="cert":archive.append(data);done+=v
    else:opened.append(v[0])
raw=zlib.compress(json.dumps(archive,separators=(",",":"),default=int).encode(),9)
print("certified completion IDs",sorted(done),"\nopen quotient IDs",opened,
      "\ncertificates",len(archive),"bytes",len(raw),"sha256",hashlib.sha256(raw).hexdigest())
if len(raw)<14000:print("certificate-zlib-base85",base64.b85encode(raw).decode())
```

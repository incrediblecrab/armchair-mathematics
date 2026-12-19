```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import time,itertools as it,math
from fractions import Fraction as F
from functools import reduce
import numpy as np, sympy as sp, networkx as nx
from scipy.optimize import linprog,minimize
start=time.monotonic()
rng=np.random.default_rng(10891)
rows={}
def add(a,b,label):
    v=[F(x) for x in [*a,b]]
    d=math.lcm(*(x.denominator for x in v))
    z=[int(x*d) for x in v]
    g=reduce(math.gcd,map(abs,z))
    if g:rows.setdefault(tuple(x//g for x in z),label)
def row(M,label):
    add([M[j+5]-M[j+4]-5*M[j+3]-3*M[j+2] for j in range(4)],
        9-(M[4]+2*M[3]+M[2])/16,label)
def exact(B,S,D,label):
    B=np.array(B,dtype=object);S=np.array(S,dtype=object)
    n=int(sum(S));Q=B*S[None,:]
    X=np.eye(len(S),dtype=object);M=[F(len(S))]
    for j in range(1,9):
        X=X@Q;M.append(F(int(np.trace(X)))*(F(4,n*D)**j))
    M[2]+=F(16*int(S@(B*(D-B))@S),n*n*D*D)
    row(M,label)
def center():
    K=list(rows)
    V=np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in K])
    a=linprog([0]*4+[-1],A_ub=np.column_stack((V[:,:4],np.ones(len(K)))),
        b_ub=V[:,4],bounds=[(None,None)]*5,method="highs-ds")
    assert a.success
    print("center",len(K),a.x,flush=True)
    ids=np.flatnonzero(a.ineqlin.marginals < -1e-8)
    print("binding",[str(rows[K[i]])[:125] for i in ids],flush=True)
    if a.x[-1]<-1e-10:
        S=[K[i] for i in ids]
        N=sp.Matrix([s[:4] for s in S]).T.nullspace()
        assert len(N)==1
        v=N[0]*sp.ilcm(*(t.q for t in N[0]))
        if v[0]<0:v=-v
        T=v.T*sp.Matrix(S)
        assert min(v)>0 and list(T)[:4]==[0]*4 and T[4]<0
        for s,t in zip(S,v):print("CERT",rows[s],s,t)
        print("EXACT SUM",list(T));raise SystemExit
    return a.x[:4]
add([1,3,9,27],-F(1,32),"derivative")
for i in range(-128,192):
    x=F(i,64)
    add([(3-x)*x**j for j in range(4)], F(1,16)-(1/(1+x)**2 if x>=0 else 0),("point",str(x)))
for r in (2,3,4):
    C=1-np.eye(r,dtype=int)
    for j in range(1,32):exact(C*j,[1]*r,32,("balanced thinning",r,j,32))
    for j in range(1,25):exact(C,[8]*(r-1)+[j],1,("multipartite",[8]*(r-1)+[j]))
    for j in (20,100):exact(C,[j]*(r-1)+[j+1],1,("multipartite",[j]*(r-1)+[j+1]))
for k in range(1,7):
    t=2**k
    for s in range(t//2,t):
        b=[sum(1-2*((a&x).bit_count()%2) for x in range(s)) for a in range(t)]
        row([F((3**j+3*(-1)**j)*sum(x**j for x in b),t**j) for j in range(9)],
            ("XOR interval",k,s))
record=nx.from_graph6_bytes(rb"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
R=nx.to_numpy_array(record,dtype=int)
tt=(272,197,759,720,1064,998,1200,768,811,177,215,665,783,794,712,1079,1078,820,941,1029)
exact(R,[i*i for i in tt],1,"recorded")
def coeff(c):
    h=np.convolve(c,[-3.,1.]);h[0]+=1/16
    return np.convolve(h,[0.,0.,1.,2.,1.])
poly=np.polynomial.polynomial.polyval

# A profile partitions the unordered allowed edge positions into common
# probability variables, and vertices into orbits with equal weights.
def opt(c,C,wi,ei,mode,init=None):
    n=len(C);I,J=np.nonzero(np.triu(C,1))
    wj=np.bincount(wi);nz=len(wj);ne=max(ei)+1
    p=coeff(c);p1=np.arange(1,9)*p[1:];h0=p[2]
    B=np.zeros((n,n))
    def fun(z):
        u=z[:nz];norm=np.linalg.norm(u)
        vv=u/norm;v=vv[wi]/np.sqrt(wj[wi]);w=v*v
        B[I,J]=B[J,I]=z[nz:][ei]
        e,L=np.linalg.eigh(4*v[:,None]*B*v[None,:])
        V=B*(1-B);Vw=V@w
        val=poly(e,p).sum()+16*h0*(w@Vw)
        H=(L*poly(e,p1[1:]))@L.T;BW=B*v[None,:]
        gw=16*np.einsum("ij,ij->i",BW@H,BW)+32*h0*Vw
        gu=2*vv*(np.bincount(wi,gw/wj[wi],minlength=nz)-w@gw)/norm
        P=(L*poly(e,p1))@L.T
        gb=8*v[I]*v[J]*P[I,J]+32*h0*w[I]*w[J]*(1-2*z[nz:][ei])
        return -val,-np.r_[gu,np.bincount(ei,gb,minlength=ne)]
    u=np.ones(nz) if mode%3==0 else rng.uniform(.25,1.3,nz)
    if init is not None:u=np.sqrt(init[0]*nz)
    if mode%4==0:a=np.ones(ne)
    elif mode%4==1:a=rng.uniform(.25,.95,ne)
    elif mode%4==2:a=(rng.random(ne)<rng.uniform(.4,.96)).astype(float)
    else:a=np.where(rng.random(ne)<.6,1.,rng.uniform(.01,.6,ne))
    if init is not None:a=init[1]
    sol=minimize(fun,np.r_[np.maximum(u,1e-4),a],jac=True,method="L-BFGS-B",
              bounds=[(.0001,6.)]*nz+[(0.,1.)]*ne,
              options={"maxiter":130,"ftol":2e-13,"gtol":1e-7,"maxcor":10})
    w=sol.x[:nz]**2;w/=w.sum();w=w[wi]/wj[wi]
    B[I,J]=B[J,I]=sol.x[nz:][ei]
    return -sol.fun,w,B
def profile(C,mode):
    n=len(C);I,J=np.nonzero(np.triu(C,1))
    if mode==0:return np.arange(n),np.arange(len(I))
    r,t=mode
    # r exchangeable colors, t latent communities. Class-color
    # correlations are also tested with separate within-one-color-pair laws.
    wi=np.tile(np.arange(t),r)
    i,j=I%t,J%t
    return wi,np.unique(np.minimum(i,j)*t+np.maximum(i,j),return_inverse=True)[1]

def save(B,w):
    S=np.rint(w*10000).astype(int);keep=np.flatnonzero(S)
    S=S[keep].tolist();D=1000
    M=np.rint(D*B[np.ix_(keep,keep)]).astype(int)
    g=reduce(math.gcd,map(int,M.flat),D);M//=g;D//=g
    label=("graphon" if D>1 else "blow-up",S,D,M[np.triu_indices(len(S),1)].tolist())
    exact(M,S,D,label)
def joined(A,B):
    return np.block([[A,np.ones((len(A),len(B)),int)],[np.ones((len(B),len(A)),int),B]])
def arr(G):return nx.to_numpy_array(G,dtype=int)
cores=[]
for r in (2,3,4):
    for t in (2,3,4,5,7):
        C=np.kron(1-np.eye(r,dtype=int),np.ones((t,t),int))
        cores.append((f"K{r} symmetric x{t}",C,(r,t)))
        if r==4 and t<=4:cores.append((f"K4 full x{t}",C,0))
for s in (5,7,9):
    C=arr(nx.complement(nx.cycle_graph(s)))
    if s==5:C=joined(C,C)
    elif s==7:C=joined(C,np.zeros((1,1),int))
    cores.append((f"cocycle{s}",C,0))
cores.append(("record",R,0))
# K5-free subgraphs of independent-cell blow-ups of <i,j> disjointness
# graphs and circular complete graphs, including non-four-colorable ones.
for s in (7,8,9):
    pairs=list(it.combinations(range(s),2))
    C=np.array([[not set(x).intersection(y) for y in pairs] for x in pairs],int)
    cores.append((f"KG{s}",C,0))
for s in (13,14,17,18,19):
    l=s//5+1
    ii=np.arange(s);dist=abs(ii-ii[:,None])
    C=(np.minimum(dist,s-dist)>=l).astype(int)
    cores.append((f"circle{s}/{l}",C,0))

# Screen every K5-free one-vertex extension of the seven-vertex atlas,
# including nonmaximal supports. Uniform and nonuniform weights and uniform
# thinning are cheap to scan together; promote hard points to local searches.
ext=[];ix=np.triu_indices(8,1)
for G in nx.graph_atlas_g():
    if len(G)!=7:continue
    cl=list(nx.find_cliques(G))
    if max(map(len,cl))>=5:continue
    q=np.arange(128,dtype=int)
    for s in cl:
        if len(s)==4:
            mask=sum(1<<j for j in s);q=q[(q&mask)!=mask]
    C=np.zeros((len(q),8,8),np.int8);C[:,:7,:7]=arr(G)
    C[:,7,:7]=C[:,:7,7]=(q[:,None]>>np.arange(7))%2
    ext.append(C)
ext=np.concatenate(ext)
print("8-core extensions",len(ext),flush=True)
spectra=[]
for j in range(4):
    W=np.ones((len(ext),8)) if j==0 else rng.gamma(2.5,1,(len(ext),8))
    W/=W.sum(1)[:,None]
    S=np.sqrt(W)
    eig=np.linalg.eigvalsh(4*S[:,:,None]*ext*S[:,None,:])
    spectra.append((W,eig))
def extreme(c):
    vals=np.full(len(ext),-1.);wbest=np.zeros((len(ext),8));dbest=np.ones(len(ext))
    p=coeff(c)
    for W,e in spectra:
        tr2=(e*e).sum(1)
        for d in (.55,.70,.83,.94,1.):
            a=poly(d*e,p).sum(1)+p[2]*d*(1-d)*tr2
            good=a>vals
            wbest[good]=W[good];dbest[good]=d;vals[good]=a[good]
    ids=np.argsort(vals)[::-1];seen=set();out=[]
    for i in ids:
        key=tuple(np.round(spectra[0][1][i],7))
        if key in seen:continue
        seen.add(key);out.append((ext[i],wbest[i],dbest[i]))
        if len(out)==60:break
    print("screen highest",vals[ids[0]],flush=True)
    return out

for rnd in range(8):
    c=center();new=0;worst=(0,None)
    def attack(name,C,mode,tries,initial=None):
        global new,worst
        wi,ei=profile(C,mode)
        for k in range(tries):
            val,w,B=opt(c,C,wi,ei,k,initial if k==0 else None)
            if val>worst[0]:worst=val,name
            if val>9.0000005:
                old=len(rows);save(B,w);new+=len(rows)>old
    for i,(C,w,d) in enumerate(extreme(c)):
        if not C.any():continue
        attack(f"atlas{i}",C,0,3,(w,np.full(int(C.sum())//2,d)))
    for name,C,mode in cores:
        attack(name,C,mode,16 if len(C)<25 else 7)
        if time.monotonic()-start>235:break
    print("round",rnd,"worst",worst,"new",new,"seconds",round(time.monotonic()-start,1),flush=True)
    if not new or time.monotonic()-start>235:break
c=center()
# Independently certify the continuous interval constraints for a rational
# center, using positivity of exact Bernstein coefficients on subdivisions.
from math import comb
cq=[F(round(x*10**8),10**8) for x in c]
y=sp.Symbol("y")
S=sum(sp.Rational(z.numerator,z.denominator)*y**j for j,z in enumerate(cq))
h=sp.Rational(1,16)+(y-3)*S
g=sp.cancel(((y+1)**2*h-1)/(3-y))
def bernstein(f,lo,hi):
    P=sp.Poly(f,y);coef=P.all_coeffs()[::-1];m=P.degree()
    for lev in range(11):
        low=None
        for t in range(2**lev):
            a=sp.Rational(lo)+(hi-lo)*sp.Rational(t,2**lev);b=sp.Rational(hi-lo,2**lev)
            power=[sum(coef[k]*comb(k,i)*a**(k-i) for k in range(i,m+1))*b**i for i in range(m+1)]
            for j in range(m+1):
                u=sum(power[i]*sp.Rational(comb(j,i),comb(m,i)) for i in range(j+1))
                if low is None or u<low:low=u
        if low>=0:return lev,low
    return None
print("rational c",list(map(str,cq)),"Bernstein h[-2,0],g[0,3]",bernstein(h,-2,0),bernstein(g,0,3))
slacks=[]
for k,label in rows.items():
    slack=(k[4]-sum(a*z for a,z in zip(k,cq)))/max(map(abs,k))
    slacks.append(slack)
print("exact minimum normalized slack",str(min(slacks)),"of",len(rows),"rows")
```

```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import time, zlib, base64, hashlib
from fractions import Fraction as F
from itertools import combinations as C, permutations, product
from math import lcm
import numpy as np
import networkx as nx
import sympy as S
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog

# Exactify the reduced (11,7,16) Gram system. Export the entire witness,
# not just its hash, with no numerical eigensolver needed for verification.
start = time.monotonic()
def canon(g):
    def rec(P):
        while True:
            ms = [sum(1<<j for j in c) for c in P]; Q = []
            for c in P:
                b = {}
                for i in c:
                    b.setdefault(tuple((g[i]&m).bit_count() for m in ms), []).append(i)
                Q.extend(b[k] for k in sorted(b))
            if len(Q)==len(P): break
            P=Q
        for j,c in enumerate(P):
            reps=[]
            for x in c:
                if all((g[x]^g[z]) & ~((1<<x)|(1<<z)) for z in reps): reps.append(x)
            if len(reps)>1:
                return min(rec(P[:j]+[[x],[z for z in c if z!=x]]+P[j+1:]) for x in reps)
        p=sum(P,[])
        return tuple(sum(((g[i]>>z)&1)<<j for j,z in enumerate(p)) for i in p)
    return rec([list(range(len(g)))])
gs=set()
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(k)>=4 for k in nx.find_cliques(G)): continue
    g=tuple(sum(1<<j for j in G[i]) for i in range(7))
    tri=[sum(1<<i for i in c) for c in C(range(7),3) if all(g[i]>>j&1 for i,j in C(c,2))]
    for m in range(128):
        if not any(t&m==t for t in tri):
            gs.add(canon(tuple(q+(((m>>i)&1)<<7) for i,q in enumerate(g))+(m,)))
gs=sorted(gs); ng=len(gs); assert ng==6431
E=list(C(range(8),2)); ix={e:i for i,e in enumerate(E)}
def pos(i,j): return ix[min(i,j),max(i,j)]
A=np.array([sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(E)) for g in gs],np.uint32)
tight=np.array([all((g[i]>>j)&1 or g[i]==g[j] for i,j in E) for g in gs])
fc=[0,0,45,50,-31,-25,16,3,-2]
terms=[]
for k in range(2,9):
    mm=[]
    for c in C(range(8),k):
        if k==2: mm.append(1<<pos(*c)); continue
        for t in permutations(c[1:]):
            if t[0]>t[-1]: continue
            h=(c[0],)+t
            mm.append(sum(1<<pos(h[j-1],h[j]) for j in range(k)))
    M=np.array(mm,np.uint32)
    cnt=np.concatenate([((a[:,None]&M)==M).sum(axis=1) for a in np.array_split(A,50)])
    terms.append((F(fc[k]*3**k,45*len(M)),cnt))
L=lcm(*(q.denominator for q,_ in terms))
ri=4*L-sum(int(q*L)*cnt for q,cnt in terms)

e5=list(C(range(5),2)); i5={e:i for i,e in enumerate(e5)}
def rel(m,p):
    return sum(((m>>i5[tuple(sorted((p[x],p[z])))])&1)<<i for i,(x,z) in enumerate(e5))
exps=[(0,1)+p for p in permutations((2,3,4))]
orb=[tuple(sorted(set(rel(m,p) for p in exps))) for m in range(1024)]
bad=[sum(1<<i5[e] for e in C(c,2)) for c in C(range(5),4)]
flags=sorted({min(orb[m]) for m in range(1024) if not any(m&t==t for t in bad)},
             key=lambda m:(m&1,m))
fi={m:i for i,m in enumerate(flags)}
lu=np.array([fi.get(min(z),-1) for z in orb]); nf=len(flags)
cc=[]
for x,z in permutations(range(8),2):
    rem=set(range(8))-{x,z}; V={}
    for t in C(sorted(rem),3):
        p=(x,z)+t
        V[t]=lu[sum((((A>>pos(p[i],p[j]))&1)<<k) for k,(i,j) in enumerate(e5))]
    cc.extend((v*nf+V[tuple(sorted(rem-set(t)))]).astype(np.int32) for t,v in V.items())
code=np.array(cc).T.copy()
P=sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                     np.arange(ng+1,dtype=np.int32)*1120),shape=(ng,nf*nf))
P.sum_duplicates(); del cc,code
flags=np.array(flags)
labels=[[424,6,128,130,138,384,388,20,134,150,182],
        [2,6,22,130,388,134,150],
        [2,18,148,424,6,22,58,128,130,138,156,384,388,134,146,150]]
systems=[]; raws=[]; divs=[]; Smax=1
for (b,parity),ms in zip([(0,1),(0,-1),(1,1)],labels):
    I=np.flatnonzero(flags%2==b)
    PI=P[:,(I[:,None]*nf+I).ravel()].tocsr()
    w=np.zeros(nf,int)
    for ex in product(range(3),repeat=3):
        col=(0,b)+ex
        w[lu[sum(int(col[i]!=col[j])<<k for k,(i,j) in enumerate(e5))]]+=1
    vs=[]
    for m in ms:
        s=rel(m,(1,0,2,3,4))
        def feat(z): return sum(((flags[I]&t)==t).astype(np.int64) for t in orb[z])
        v=feat(m)+parity*feat(s); v=27*v-w[I]@v
        vs.append(v//np.gcd.reduce(abs(v)))
    V=np.array(vs).T.copy()
    # Use dyadic feature normalization for convenient integer verification.
    d=np.array([1<<(int(max(abs(v)))-1).bit_length() for v in vs],np.int64)
    Smax=max(Smax,int(max(d)))
    X,R=np.linalg.qr(V.astype(float))
    h,k=np.tril_indices(len(ms))
    def grams(X):
        return np.column_stack([PI@(X[:,None,h[j:j+16]]*X[None,:,k[j:j+16]]).reshape(len(X)**2,-1)
                                for j in range(0,len(h),16)])
    systems.append((grams(X),h,k,R,d))
    raws.append(grams(V)*(1+(h!=k))); divs.append(d[h]*d[k])
    print("basis",b,parity,"labels",ms,"feature divisors",d.tolist(),flush=True)
Z=1120*Smax**2
M=np.column_stack([g*(Smax**2//d) for g,d in zip(raws,divs)])
# M/Z is the Gram row of the averaged flag product, off-diagonals doubled.
print("cycle denominator",L,"Gram denominator",Z,"setup seconds",time.monotonic()-start,flush=True)

def solve(eps,buffer,cap):
    target=ri/L-buffer*(~tight)
    for G,h,k,R,d in systems: target-=eps*G[:,h==k].sum(axis=1)
    W=np.flatnonzero(tight); cols=np.empty((ng,0)); tags=[]
    for it in range(cap):
        if time.monotonic()-start>215: return
        nc=len(tags)
        lp=linprog([1]+[0]*nc,A_ub=np.c_[-np.ones(len(W)),cols[W]],
                   b_ub=target[W],bounds=(0,None),method="highs-ds",
                   options={"primal_feasibility_tolerance":1e-8,"dual_feasibility_tolerance":1e-8})
        if not lp.success: return
        de=lp.x[0]; x=lp.x[1:]; sl=target+de-cols@x
        if it%20==0: print("iteration",it,"delta",de,"worst",sl.min(),flush=True)
        if de<1e-8 and sl.min()>-1e-7:
            out=[]
            for b,(G,h,k,R,d) in enumerate(systems):
                Q=eps*np.eye(len(R))
                for t,(bb,u,scale) in zip(x,tags):
                    if b==bb and t>0: Q+=t/scale*np.outer(u,u)
                T=d[:,None]*np.linalg.inv(R)
                Q=1120*T@Q@T.T
                out.extend(Q[h,k])
            return np.array(out)
        mu=-lp.ineqlin.marginals; W0=W
        active=W[(mu>1e-9)|(sl[W]<5e-6)|tight[W]]
        if len(W)>750: W=np.union1d(active,np.argsort(sl)[:150])
        viol=np.flatnonzero(sl < -2e-8)
        if len(viol): W=np.union1d(W,viol[np.argsort(sl[viol])[:50]])
        more=[]
        if de>1e-8 or not len(viol):
            for b,(G,h,k,R,d) in enumerate(systems):
                N=np.zeros_like(R); N[h,k]=mu@G[W0]; N[k,h]=N[h,k]
                ev,U=np.linalg.eigh(N)
                for j in range(min(7,len(R))):
                    if ev[j]>-3e-8: break
                    u=U[:,j]; col=G@((1+(h!=k))*u[h]*u[k]); scale=max(abs(col))
                    if scale: tags.append((b,u,scale)); more.append(col/scale)
            if more: cols=np.column_stack([cols]+more)
        if not more and not len(viol): return
        if len(tags)>245:
            keep=np.unique(np.r_[np.flatnonzero(x>1e-10),np.arange(max(0,nc-45),len(tags))])
            cols=cols[:,keep]; tags=[tags[j] for j in keep]

for eps,buf in [(3e-6,5e-4),(1e-6,1e-4),(1e-7,1e-5)]:
    z=solve(eps,buf,110)
    if z is not None: break
assert z is not None
mt=S.Matrix(M[tight].tolist())
rhs=S.Matrix([S.Rational(int(r)*Z,L) for r in ri[tight]])
rank=len(mt.T.rref()[1])
piv=qr(M[tight].astype(float),pivoting=True,mode="economic")[2][:rank].tolist()
assert mt[:,piv].rank()==rank
def pd(z):
    offset=0
    for ms in labels:
        n=len(ms); B=S.zeros(n)
        for i in range(n):
            for j in range(i+1):
                B[i,j]=B[j,i]=z[offset]; offset+=1
        # Exact Gaussian elimination without pivoting is the LDL^T test.
        while B.rows:
            if B[0,0]<=0: return False
            B=B[1:,1:]-B[1:,:1]*B[:1,1:]/B[0,0]
    return True

for D in [10**k for k in range(1,13)]:
    zi=[S.Integer(round(float(v)*D)) for v in z]
    corr=mt[:,piv].gauss_jordan_solve(D*rhs-mt*S.Matrix(zi))[0]
    for j,c in zip(piv,corr): zi[j]+=c
    if not pd(zi): continue
    den=lcm(*(int(v.q) for v in zi))
    ints=np.array([int(v*den) for v in zi],object)
    res=ri.astype(object)*(D*den*Z)-L*(M.astype(object)@ints)
    if min(res)>=0 and min(res[~tight])>0: break
else:
    raise ArithmeticError("rounding failed")
assert sum(res==0)==10 and all(res[tight]==0)
s=",".join(map(str,zi))
enc=base64.b64encode(zlib.compress(s.encode("ascii"),9)).decode("ascii")
print("EXACT REDUCED CERTIFICATE: sizes",list(map(len,labels)),"Gram entries",len(zi),
      "rounding denominator",D,"PD blocks",len(labels),"zero residuals",sum(res==0))
print("minimum strict residual",F(int(min(res[~tight])),L*D*den*Z))
print("explicit lower triangles: decode base64, inflate zlib, split commas, divide every rational by",D)
print(enc)
print("sha256 raw comma-delimited lower triangles:",hashlib.sha256(s.encode("ascii")).hexdigest())
```

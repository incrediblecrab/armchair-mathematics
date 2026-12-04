```python
from math import comb, prod, factorial
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, block_diag

# Discrete Gram blocks for the parity extension. A slice contrast on j
# disjoint coordinate pairs is an INTEGER on every layer. Its entire layer
# vector is in a Krawtchouk space of dimension at most four. Enumerate that
# lattice in the layer boxes, and require the correlation Gram block to be
# a convex combination of the enumerated rank-one matrices, not merely PSD.
start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))
def scaled(M):
    q=int(sp.ilcm(1,1,*(sp.denom(x) for x in M)))
    return np.array(q*M,dtype=np.int64),q
D=(1,3,5,7)
sz=[C(16,j) for j in range(17)]
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
L=T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
profiles=[(85,15,n) for n in range(114,120)]+[(85,16,n) for n in range(116,121)]
md=720720
bd=factorial(16)

def canon(a,b,t):
    orb=[]
    for i,j in product(range(2),repeat=2):
        p,q=(16-a if i else a),(16-b if j else b)
        r=(t,a-t,b-t,16-a-b+t)[2*i+j]
        orb.append(((min(p,q),max(p,q),r),(-1)**(i+j)))
    key=min(x for x,s in orb)
    signs={s for x,s in orb if x==key}
    return key,0 if len(signs)==2 else signs.pop()
tab={(a,b,t):canon(a,b,t) for a in range(9) for b in range(17)
     for t in range(max(0,a+b-16),min(a,b)+1)}
keys=sorted({x for x,s in tab.values() if s})
V=len(keys)
index={x:i+1 for i,x in enumerate(keys)}
tab={u:s*index.get(x,0) for u,(x,s) in tab.items()}
def add(v,a,b,t,c):
    i=tab[a,b,t]
    if i: v[abs(i)-1]+=c if i>0 else -c
E=[]; src=[]
for a in range(9):
    for d in (9,11,13,15):
        for p in range(max(0,d-16+a),min(a,d)+1):
            v=np.zeros(V,dtype=np.int64)
            for i,j in product(range(a+1),range(17-a)):
                add(v,a,i+j,i,K(a,i,p)*K(16-a,j,d-p))
            if v.any(): E.append(v//np.gcd.reduce(v));src.append(None)
    for b in range(a,9):
        v=np.zeros(V,dtype=np.int64)
        for t in range(a+1): add(v,a,b,t,C(a,t)*C(16-a,b-t))
        if v.any(): E.append(v);src.append((a,b))

def boxes(N):
    lo=[];hi=[]
    for a,b,t in keys:
        H=sz[a]*C(a,t)*C(16-a,b-t)
        A=H*N[a]//sz[a];B=H*N[b]//sz[b]
        if a==b==t:
            lo.append(bd);hi.append(bd);continue
        def cap(s,u):
            n=N[a] if s else sz[a]-N[a]
            m=N[b] if u else sz[b]-N[b]
            return n*m-(n if a==b and s==u else 0)
        zl=max(0,A+B-H,A-cap(1,0),B-cap(0,1))
        zh=min(A,B,cap(1,1),cap(0,0)-H+A+B)
        if a==b: zl+=zl%2;zh-=zh%2
        lo.append((bd//H)*(H-2*A-2*B+4*zl))
        hi.append((bd//H)*(H-2*A-2*B+4*zh))
    return np.array(lo),np.array(hi)

def run(k,n1,n2):
    S=L*sp.Matrix([sp.Rational(k,32),-1,2*n1-16,2*n2-120])
    N=[int((sz[j]+S[j])/2) for j in range(9)]
    ng=[sz[j]-N[j] for j in range(9)]
    mn=[(2*N[j]-sz[j])*(md//sz[j]) for j in range(9)]
    lo,hi=boxes(N)
    base=np.array(E)
    Arows=list(base)+list(-base)
    eb=[0 if u is None else sz[u[1]]*mn[u[0]]*mn[u[1]] for u in src]
    rhs=eb+[-x for x in eb]
    feature=[]; offsets=[]
    for j in range(1,8):
        levels=list(range(j,9))
        # Fixed-pair contrast h_a of the NEGATIVE indicator on weight a:
        # only states splitting all j pairs contribute. Each character
        # contributes zero unless it meets every pair in exactly one index;
        # summing its remaining signs gives K(16-2j,a-j,d-j).
        M=sp.Matrix([[K(16-2*j,a-j,d-j) for d in D if d>=j] for a in levels])
        dim=M.cols
        if j==1:
            # Instead of a contrast on two coordinates, keep the full marked
            # count B_i(a). Its centered vector 16B_i(a)-a*ng[a] is in M.
            low=np.array([max(0,ng[a]-C(15,a)) for a in levels])
            high=np.array([min(ng[a],C(15,a-1)) for a in levels])
        else:
            high=np.array([min(ng[a],N[a],2**(j-1)*C(16-2*j,a-j)) for a in levels])
            low=-high
        J=min((s for s in combinations(range(len(levels)),dim) if M[list(s),:].det()),
              key=lambda s:prod(int(high[i]-low[i]+1) for i in s))
        J=list(J);ls=[levels[i] for i in J]
        F,den=scaled(M*M[J,:].inv())
        widths=high[J]-low[J]+1
        total=prod(map(int,widths))
        allv=[]
        for first in range(0,total,32768):
            u=np.arange(first,min(total,first+32768),dtype=np.int64)
            z=np.empty((len(u),dim),dtype=np.int64)
            for i in range(dim):
                z[:,i]=low[J[i]]+u%widths[i];u//=widths[i]
            if j==1:
                shift=np.array([a*ng[a] for a in levels])
                v=(16*z-shift[J])@F.T+den*shift
                q=16*den
            else:
                v=z@F.T;q=den
            ok=np.all((v%q==0)&(v>=q*low)&(v<=q*high),axis=1)
            if j>1:
                # v and -v give identical features.
                for i in range(dim):
                    ok&=~(np.all(z[:,:i]==0,axis=1)&(z[:,i]<0))
            allv.append(v[ok]//q)
        X=np.concatenate(allv)
        if not len(X): return "empty lattice",j
        ofs=len(rhs);offsets.append(ofs)
        local=[]
        def row(cv,fv,b=0,equal=True):
            Arows.append(cv);local.append(fv);rhs.append(int(b))
            if equal: Arows.append(-cv);local.append(-fv);rhs.append(-int(b))
        zero=np.zeros(V,dtype=np.int64)
        if j==1:
            for i,a in zip(J,ls):
                row(zero,16*X[:,i],md**2*a*ng[a])
        else:
            # E|h_a| is at most the expected number of negative (or
            # positive) points hitting the contrast, even on sparse layers.
            for i,a in enumerate(levels):
                size=2**j*C(16-2*j,a-j)
                row(zero,sz[a]*abs(X[:,i]),md**2*size*min(ng[a],N[a]),False)
        for r,s in combinations_with_replacement(range(dim),2):
            a,b=ls[r],ls[s]
            cv=zero.copy(); constant=0
            if j==1:
                # 64 E[B_i(a)B_i(b)] = sum H*t*(1-mu_a-mu_b+C).
                for t in range(a+1):
                    v=sz[a]*C(a,t)*C(16-a,b-t)*t
                    add(cv,a,b,t,-v)
                    constant+=v*(md-mn[a]-mn[b])*md
                fv=64*X[:,J[r]]*X[:,J[s]]
            else:
                # 4 E[h_a h_b] equals the signed orbit sum of C, since
                # every contrast annihilates constants.
                size=2**j*C(16-2*j,a-j)
                for h,t in product(range(j+1),range(a-j+1)):
                    v=size*(-1)**h*C(j,h)*C(a-j,t)*C(16-j-a,b-j-t)
                    if v: add(cv,a,b,j-h+t,-v)
                fv=4*X[:,J[r]]*X[:,J[s]]
            row(cv,fv,constant)
        feature.append(np.array(local,dtype=np.int64))
    A=np.array(Arows)
    # Restricted-master LP. Omitted type columns are priced in every round.
    # A positive slack is used ONLY after checking a separating functional
    # against EVERY type in every finite block with exact arithmetic.
    active=[list(range(min(4,g.shape[1]))) for g in feature]
    scale=np.maximum(1,abs(A).max(axis=1))
    for o,g in zip(offsets,feature):
        scale[o:o+len(g)]=np.maximum(scale[o:o+len(g)],abs(g).max(axis=1))
    br=np.array([float(v)/md**2 for v in rhs])/scale
    rhs=np.array(rhs,dtype=object)
    for it in range(100):
        if time.monotonic()-start>244: return "budget",it
        H=block_diag([csr_matrix(g[:,I]/scale[o:o+len(g),None])
                      for g,I,o in zip(feature,active,offsets)],format="csr")
        na=sum(map(len,active))
        H=vstack((csr_matrix((offsets[0],na)),H),format="csr")
        mat=hstack((csr_matrix(A/scale[:,None]),H,-np.ones((len(A),1))),format="csr")
        norm=hstack((csr_matrix((7,V)),block_diag([np.ones((1,len(I))) for I in active]),
                     csr_matrix((7,1))),format="csr")
        res=linprog(np.r_[np.zeros(V+na),1],A_ub=mat,b_ub=br,A_eq=norm,b_eq=np.ones(7),
                    bounds=list(zip(lo/bd,hi/bd))+[(0,None)]*(1+na),method="highs")
        if not res.success: return res.message,it
        if res.fun<1e-10: return "not excluded",it
        y=np.maximum(0,-res.ineqlin.marginals)/scale
        I=np.flatnonzero(y)
        ratios=[float(y[i]).as_integer_ratio() for i in I]
        den=max(q for _,q in ratios)
        z=np.zeros(len(A),dtype=object)
        z[I]=[p*(den//q) for p,q in ratios]
        w=z[I]@A[I]
        lower=sum(min(int(v)*int(a),int(v)*int(b)) for v,a,b in zip(w,lo,hi))
        added=0
        for o,g,act in zip(offsets,feature,active):
            zz=z[o:o+len(g)]
            ids=np.flatnonzero(zz)
            vals=zz[ids]@g[ids] if len(ids) else np.zeros(g.shape[1],dtype=np.int64)
            lower+=bd*int(vals.min())
            price=np.asarray(y[o:o+len(g)]@g,dtype=float)
            worst=min(price[act]); price[act]=np.inf
            new=[int(h) for h in np.argsort(price)[:16] if price[h]<worst-1e-14]
            act.extend(new);added+=len(new)
        if md**2*lower>bd*int(z[I]@rhs[I]):
            return "exactly excluded",(it,[g.shape[1] for g in feature],na)
        if not added: return "no verified separation",it
    return "round cap",it

stats=Counter()
for pr in profiles:
    status,detail=run(*pr);stats[status]+=1
    print(pr,status,detail,"elapsed",round(time.monotonic()-start,1),flush=True)
    if status=="budget": break
print("discrete slice Gram results",dict(stats),"unprocessed",len(profiles)-sum(stats.values()))
```

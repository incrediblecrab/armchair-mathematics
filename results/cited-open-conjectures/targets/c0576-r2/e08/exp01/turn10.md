```python
from itertools import combinations as cb, permutations
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# Certify the h=4 branch with exact integer lower bounds, not floating MIP
# bounds. Every LP multiplier is rounded and its residual charged against
# the whole variable box. The numerical solver need not be correct.
E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left); left-={tuple(sorted(g[x] for x in t)) for g in grp}
    anc=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)):
            anc.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in anc): reps.append((t,*anc[0]))

ix={s:i for i,s in enumerate(F)}
cov=[(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]
pairs=[(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]
def prop(lo,hi):
    while True:
        old=sum(hi[s]-lo[s] for s in F)
        for x,y,i,j in pairs:
            lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
            hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
            if lo[j]>hi[j] or lo[i]>hi[i] or hi[x]<lo[x] or hi[y]<lo[y]: return False
        for x,y in cov:
            hi[x]=min(hi[x],hi[y]); lo[y]=max(lo[y],lo[x])
            if hi[x]<lo[x] or lo[y]>hi[y]: return False
        if sum(hi[s]-lo[s] for s in F)==old: return True

n0=len(F); U0=[]; T0=[]
for B in F:
    for A in F:
        if A==B or not sub(A,B): continue
        mid=[s for s in F if s not in (A,B) and sub(A,s) and sub(s,B)]
        k=rk[B]-rk[A]
        if k==1:
            U0.append(({ix[A]:1,ix[B]:-1},0)); continue
        atoms=[s for s in mid if rk[s]==rk[A]+1]
        if k==2:
            U0.append(({ix[A]:1-len(atoms),ix[B]:-1,**{ix[s]:1 for s in atoms}},0)); continue
        aids={s:n0+i for i,s in enumerate(atoms)}; n0+=len(atoms)
        T0.append(({ix[A]:1,ix[B]:-1,**{j:1 for j in aids.values()}},0))
        for s in mid:
            U0.append(({ix[A]:-1,ix[s]:1,**{j:-1 for f,j in aids.items() if sub(f,s)}},0))
def mat(rows,n):
    ii,jj,vv=zip(*((i,j,v) for i,(ds,b) in enumerate(rows) for j,v in ds.items() if v))
    return coo_matrix((np.array(vv,dtype=np.int64),(ii,jj)),shape=(len(rows),n)).tocsr(),np.array([b for _,b in rows],dtype=np.int64)

def model(lo,hi,l,d):
    vl=[lo[s] for s in F]+[0]*(n0-len(F)); vh=[hi[s] for s in F]+[8]*(n0-len(F))
    U=U0.copy(); T=T0.copy(); cost=[0]*n0; bits={}
    def var(a,b,c=0):
        j=len(vl); vl.append(a); vh.append(b); cost.append(c); return j
    for s in L+R+H:
        eq={ix[s]:-1}
        for k in range(1,hi[s]+1):
            j=var(int(lo[s]>=k),1)
            bits[s,k]=j; eq[j]=1
            if k>1: U.append(({j:1,bits[s,k-1]:-1},0))
        T.append((eq,0))
    for x,y in cov:
        if y==E or rk[x]<2: continue
        for k in range(lo[x]+1,hi[x]+1):
            if k>lo[y]: U.append(({bits[x,k]:1,bits[y,k]:-1},0))
    # Integral cover cuts derived from z(x)+z(y)<=z(i)+z(j).
    for x,y,i,j in pairs:
        if rk[x]<2 or rk[y]<2: continue
        if hi[x]+hi[y]<=hi[i]+hi[j] and j==E: continue
        for a in range(lo[x]+1,hi[x]+1):
            for b in range(lo[y]+1,hi[y]+1):
                k=a+b
                if k>hi[i]+hi[j]:
                    U.append(({bits[x,a]:1,bits[y,b]:1},1))
                elif j!=E and k-hi[i]>lo[j]:
                    U.append(({bits[x,a]:1,bits[y,b]:1,bits[j,k-hi[i]]:-1},1))
    for h in H:
        if (h,4) in bits: cost[bits[h,4]]-=2
    for r in R:
        if (r,3) not in bits: continue
        u=bits[r,3]; cost[u]-=8
        if (r,4) in bits: cost[bits[r,4]]-=18
        for h in H:
            if not sub(r,h) or (h,4) not in bits: continue
            p=var(0,1,2)
            U.append(({u:1,bits[h,4]:1,bits[h,3]:-1,p:-1},0))
            if (r,4) in bits: U.append(({bits[r,4]:1,p:-1},0))
    sidx=None; shifts=[]
    if d>=2:
        rr=[r for r in R if sub(l,r)]
        sidx=var(sum(lo[r] for r in rr),sum(hi[r] for r in rr))
        T.append(({sidx:-1,**{ix[r]:1 for r in rr}},0))
        for t in range(2,d+1):
            shifts.append((7+(len(rr)-1)*t,t-1))
            for h in H:
                if not sub(l,h): continue
                ss=[r for r in rr if sub(r,h)]
                k0=(len(ss)-1)*t
                a=k0+lo[h]-sum(hi[r] for r in ss)
                b=k0+hi[h]-sum(lo[r] for r in ss)
                p=var(0,max(a*(a-1)//2,b*(b-1)//2),2*(t-1))
                for k in range(a-1,b+1):
                    U.append(({ix[h]:k,p:-1,**{ix[r]:-k for r in ss}},k*(k+1)//2-k*k0))
    M,B=mat(U,len(vl)); N,J=mat(T,len(vl))
    return M,B,N,J,np.array(vl),np.array(vh),np.array(cost),bits,sidx,shifts

def run_branch(mod,until):
    M,B,N,J,vl,vh,c0,bits,sidx,shifts=mod
    stack=[(vl,vh)]; counts=Counter(); worst=None
    # Infeasibility fallback: pay a penalty for uniform row violation.
    Ms=hstack([M,csr_matrix(-np.ones((len(B),1)))],format='csr')
    from scipy.sparse import vstack
    Mf=vstack([Ms,hstack([N,csr_matrix(-np.ones((len(J),1)))]),
               hstack([-N,csr_matrix(-np.ones((len(J),1)))])],format='csr')
    Bf=np.r_[B,J,-J]
    while stack and monotonic()<until:
        a,b=stack.pop(); c=c0.copy(); constant=70
        if sidx is not None:
            low,high=a[sidx],b[sidx]
            for k,w in shifts:
                p=w*(2*k-1-low-high)
                c[sidx]+=p
                constant-=w*(k-low)*(k-low-1)+p*low
        bounds=np.stack((a,b),axis=-1)
        res=linprog(c,A_ub=M,b_ub=B,A_eq=N,b_eq=J,bounds=bounds,method="highs")
        scale=1000000
        if res.success:
            y=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
            w=np.rint(res.eqlin.marginals*scale).astype(np.int64)
            delta=c*scale-M.T@ y-N.T@w
            initial=constant*scale+int(B@y)+int(J@w)
        else:
            assert res.status==2,res.message
            f=linprog(np.r_[c,10000],A_ub=Mf,b_ub=Bf,bounds=[*map(tuple,bounds),(0,None)],method="highs")
            assert f.success,f.message
            ym=np.minimum(0,np.rint(f.ineqlin.marginals*scale)).astype(np.int64)
            y=ym[:len(B)]; w=ym[len(B):len(B)+len(J)]-ym[len(B)+len(J):]
            delta=c*scale-M.T@y-N.T@w
            initial=constant*scale+int(B@y)+int(J@w)
        # Uniform integer-overflow check for all sparse and dense dot products.
        mx=max(1,max(abs(y)),max(abs(w)),max(abs(c))*scale)
        assert mx*(M.nnz+N.nnz)*max(1,max(abs(M.data)),max(abs(N.data)),max(abs(B)),max(abs(J)))*max(1,max(b))*6 < 2**63
        num=initial+int(np.maximum(delta,0)@a)+int(np.minimum(delta,0)@b)
        counts["LP"]+=1
        if num > -2*scale:
            counts["exact leaves"]+=1
            floorQ=-((-num)//(2*scale))
            worst=floorQ if worst is None else min(worst,floorQ)
            continue
        if sidx is not None and b[sidx]>a[sidx]:
            j=sidx; k=(a[j]+b[j])//2
        else:
            if not res.success: return counts,worst,len(stack)+1,"unresolved infeasible LP"
            fr=[(min(res.x[j]-a[j],b[j]-res.x[j]),j) for j in bits.values() if a[j]<b[j]]
            if not fr or max(fr)[0]<1e-7:
                return counts,worst,len(stack)+1,"unresolved integer leaf"
            _,j=max(fr); k=0
        b1=b.copy(); b1[j]=k; a1=a.copy(); a1[j]=k+1
        stack.extend([(a,b1),(a1,b)])
    return counts,worst,len(stack),"complete" if not stack else "budget"

start=monotonic(); total=Counter()
for i,(t,A,X,G) in enumerate(reps):
    lo={s:0 for s in F}; hi={s:0 if rk[s]<=1 else 8 if s==E else 4 for s in F}
    for s,k in [(E,8),(A,2),*zip(t,[3]*3),*zip(X,[1]*3),*zip(G,[4]*3)]: lo[s]=hi[s]=k
    assert prop(lo,hi)
    wide=[s for s in L if hi[s]>=2]; assert len(wide)<=1
    l=next(iter(wide),None)
    outcomes=[]
    for d in ([1] if l is None else range(1,hi[l]+1)):
        a,b=lo.copy(),hi.copy()
        if l is not None:
            b[l]=d
            if d>=2: a[l]=d
        if not prop(a,b):
            outcomes.append((d,"empty box")); continue
        if monotonic()-start>255:
            outcomes.append((d,"not started")); continue
        ans=run_branch(model(a,b,l,d),min(start+255,monotonic()+3.8))
        cn,q,n,status=ans
        outcomes.append((d,status,cn["exact leaves"],q,n)); total.update(cn)
    print(i,tuple(map(lab,t)),"(tall-line layer,status,certified leaves,least leaf Q bound,open nodes)",outcomes,flush=True)
print("totals",dict(total),"seconds",round(monotonic()-start,1))
```

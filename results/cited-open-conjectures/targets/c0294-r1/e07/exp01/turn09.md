```python
from fractions import Fraction as F
from math import comb
from functools import cache
import numpy as np
from scipy.optimize import linprog

# Keep the signed degree balance across BOTH cut sides and the separator.
# For A -> B after deleting Z, put x=sum indeg(A), y=sum outdeg(B).
# Then sum indeg(Z) = nm/2 - |B|m - x + y, before deletion.
def frontiers(c,k):
    s,N=k-1,c*k-k+1
    dp={(0,0):[(0,0)]}
    for i in range(c):
        nxt={}
        for (t,j),pairs in dp.items():
            for a in range(min(k,N//2-t)+1):
                for z in range(min(k-a,s-j)+1):
                    if s-j-z>(c-i-1)*k:
                        continue
                    b=k-a-z
                    da,db=comb(a,2)+a*z,comb(b,2)+b*z
                    nxt.setdefault((t+a,j+z),set()).update((x+da,y+db) for x,y in pairs)
        dp={}
        for key,pairs in nxt.items():
            keep=[]
            for x,y in sorted(pairs):
                if not keep or y<keep[-1][1]:
                    keep.append((x,y))
            dp[key]=keep
    return [(t,N-t,comb(t,2)+s*t-dx,comb(N-t,2)+s*(N-t)-dy)
            for t in (1,*range(3,N//2+1)) for dx,dy in dp[t,s]]

@cache
def tail(m,h):
    fair=F(sum(comb(m,j) for j in range(h+1)),2**m)
    for o in range(h+1):
        for f in range(1,m-o+1):
            a,b=m-2*o,2*f
            if 0<a<b:
                lhs=sum(comb(f,j)*a**j*(b-a)**(f-j)
                        for j in range(min(h-o,f)+1))
                assert lhs*fair.denominator<=b**f*fair.numerator
    return fair

def experiment(k):
    c=5
    n,m,s=c*k,(c-1)*k,k-1
    M=m//2
    cuts=frontiers(c,k)
    def shapes(t,u):
        # If both remaining sides have size t and t is the smaller
        # of distinct end SCCs, B must itself be a strong component.
        a=int(t>1)
        b=int(u==t and u>1)
        return (a,min(m,s+t-1-a)),(b,min(m,s+u-1-b))
    need={}
    for t,u,ca,cb in cuts:
        for j,shape in zip((t,u,s),(*shapes(t,u),(0,m))):
            need.setdefault(shape,set()).add(j)
    inf=10**14
    def separate(w):
        sums=np.cumsum(np.r_[w,0][::-1])[::-1]
        cost=sums[np.minimum(np.arange(m+1),m-np.arange(m+1))]
        data={}
        for (lo,hi),sizes in need.items():
            v=np.zeros(1,dtype=np.int64)
            parents=[None]
            for j in range(1,max(sizes)+1):
                nv=np.full(j*hi+1,inf,dtype=np.int64)
                par=np.zeros(len(nv),dtype=np.int16)
                for d in range(lo,hi+1):
                    part=nv[d:d+len(v)]
                    val=v+cost[d]
                    ok=val<part
                    part[ok]=val[ok]
                    par[d:d+len(v)][ok]=d
                parents.append(par)
                v=nv
                if j in sizes:
                    data[lo,hi,j]=(v,parents)
        def hist(shape,j,x):
            _,par=data[(*shape,j)]
            out=np.zeros(M+1,dtype=np.int64)
            for i in range(j,0,-1):
                d=int(par[i][x])
                out[min(d,m-d)]+=1
                x-=d
            assert x==0
            return out
        vals=[]
        cv=data[0,m,s][0]
        for t,u,ca,cb in cuts:
            sha,shb=shapes(t,u)
            av=data[(*sha,t)][0][:ca+1]
            bv=data[(*shb,u)][0][:cb+1]
            # Integer DP enumerates all feasible directed-degree totals,
            # relaxing realizability of the individual degree sequences.
            ix=np.arange(len(av))[:,None]
            iy=np.arange(len(bv))[None,:]
            iz=n*m//2-u*m-ix+iy
            valid=(iz>=0)&(iz<len(cv))
            obj=av[:,None]+bv[None,:]+np.where(valid,cv[np.clip(iz,0,len(cv)-1)],inf)
            i,j=map(int,np.unravel_index(obj.argmin(),obj.shape))
            L=int(obj[i,j])
            if L>=inf:
                continue
            z=int(iz[i,j])
            counts=tuple(map(int,np.cumsum(hist(sha,t,i)+hist(shb,u,j)+hist((0,m),s,z))[:-1]))
            assert sum(a*b for a,b in zip(w,counts))==L
            vals.append((L,counts))
        return vals

    probs=[2*n*F(sum(comb(m,j) for j in range(h+1)),2**m) for h in range(M)]
    w=[1]*M
    cons=set()
    best=None
    for it in range(65):
        vals=separate(w)
        L=min(x for x,h in vals)
        if L:
            E=sum(v*p for v,p in zip(w,probs))
            if best is None or E/L<best[0]:
                best=E/L,tuple(w),L
            if E<L:
                break
        new={h for v,h in vals if it==0 or v<10**7}-cons
        if not new:
            break
        cons.update(new)
        res=linprog(list(map(float,probs)),A_ub=-np.array(sorted(cons)),
                    b_ub=-np.ones(len(cons)),bounds=[(0,1)]*M,method="highs")
        assert res.success,res.message
        w=[max(0,round(v*10**7)) for v in res.x]
    p,w,L=best
    assert min(v for v,h in separate(w))==L
    assert sum(2*n*tail(m,h)*v for h,v in enumerate(w) if v)==p*L
    print("(5,%d)"%k,"failure upper",p,"passes",p<1,"iterations",it+1,flush=True)
    if p<1:
        print("  exact certificate: L =",L,"threshold weights =",w,flush=True)

for k in (10,9,3,8):
    experiment(k)
```

```python
from pathlib import Path
import sys, importlib.util, shutil, time
sys.path.insert(0, str(Path.cwd()))
print("Available here:", {s: bool(importlib.util.find_spec(s)) for s in
      ("kv3_fano","highspy","ortools","z3","pysat")}, flush=True)

# Reconstruct the instance even if the runner discarded the preceding files.
src = r'''
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
E=255
def sub(f,g):return f&g==f
def mask(s):return sum(1<<(int(i)-1) for i in s)
def name(f):return ''.join(str(i+1) for i in range(8) if f>>i&1)
lines={mask([i,j,i^j]) for i,j in combinations(range(1,8),2)}
rk=[f.bit_count()-3+min((E^f).bit_count(),2 if E^f in lines else 3) for f in range(256)]
cl=[sum(1<<i for i in range(8) if rk[f|1<<i]==rk[f]) for f in range(256)]
fl=[f for f in range(256) if cl[f]==f]
lev=[[f for f in fl if rk[f]==k] for k in range(6)]
L,R,H=lev[2:5]; V=L+R+H+[E]; n=len(V); idx={f:j for j,f in enumerate(V)}
@lru_cache(None)
def anchors(rs):
    out=[]
    for f in fl:
        xs=tuple(f&r for r in rs); js=[cl[f|r] for r in rs]
        if max(rk[x] for x in xs)<=2 and all(u&v==f for u,v in combinations(js,2)):out.append(xs)
    return out
def perm(u,v,w):
    img=(u,v,u^v,w,u^w,v^w,u^v^w,8)
    return tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256))
aut=[perm(u,v,w) for u,v,w in permutations(range(1,8),3) if u^v!=w]
def cases():
    seen=set()
    for rs in combinations(R,3):
        if rs in seen or any(cl[u|v]!=E for u,v in combinations(rs,2)):continue
        seen.update(tuple(sorted(g[r] for r in rs)) for g in aut)
        if not all(rk[x]==2 for xs in anchors(rs) for x in xs):continue
        stab=[g for g in aut if {g[r] for r in rs}==set(rs)]
        for hs in [(3,3,3)]+sorted(set(permutations((3,3,4)))):
            if hs!=min(tuple(hs[rs.index(g[r])] for r in rs) for g in stab):continue
            s=[g for g in stab if all(hs[i]==hs[rs.index(g[r])] for i,r in enumerate(rs))]
            for t in H:
                if t==min(g[t] for g in s):yield rs,hs,t
def bounds(case):
    rs,hs,t=case;l=np.zeros(n,dtype=int);u=np.full(n,6,dtype=int)
    l[-1]=u[-1]=8;l[idx[t]]=6
    for r,h in zip(rs,hs):l[idx[r]]=u[idx[r]]=h
    for xs in anchors(rs):
        for x in xs:l[idx[x]]=sum(hs)-8
    return l,u

# The primitive null cuts from three pencils have an equivalent direct
# construction. For generic members of the three pencils, their intersection
# is a moving projective line. Group pencils whose base spaces coalesce:
# each minimal tight subset I has rk(join(I))=|I|+1. Use MAXIMAL tight sets,
# which are disjoint, to get its incidences with the blowup centers.
# Here we instead recompute the rows directly using the Chow relations.
@lru_cache(None)
def mid(p,b):return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
@lru_cache(None)
def step(flag):
    out=[];ch=(0,)+flag+(E,)
    for i,(p,b) in enumerate(zip(ch,ch[1:])):
        bit=(b^p)&-(b^p)
        for f in mid(p,b):out.append((flag[:i]+(f,)+flag[i:],b if f&bit else p,f))
    return out
def pencilcuts():
    from math import gcd
    rows=set();seen=set()
    for ls in combinations(L,3):
        if ls in seen:continue
        seen.update(tuple(sorted(g[l] for l in ls)) for g in aut)
        c={():1}
        for l in ls:
            d=defaultdict(int)
            for flag,m in c.items():
                for nf,p,f in step(flag):d[nf]+=m*(int(sub(l,p))-int(sub(l,f)))
            c={k:v for k,v in d.items() if v}
        d=Counter()
        for flag,m in c.items():
            for _,p,f in step(flag): d[p]+=m;d[f]-=m
        c={f:d[f] for f in V if d[f]}
        if c:
            den=gcd(*c.values())
            rows.update(tuple(sorted((g[f],v//den) for f,v in c.items())) for g in aut)
    assert len(rows)==952
    return rows

def model():
    # Projected rank-two intervals have a single packing inequality. On
    # larger intervals use one mass per atom, with exact total. An atom's
    # entire mass can be placed on any of its new elements.
    rr=[];cc=[];dd=[];bb=[];nv=n
    def add(terms,b=0):
        i=len(bb);bb.append(b)
        for j,v in terms:
            if j>=0:rr.append(i);cc.append(j);dd.append(v)
    def h(f):return idx.get(f,-1)
    for p in fl:
        for b in fl:
            if p==b or not sub(p,b):continue
            delta=rk[b]-rk[p]
            if delta==1:
                add([(h(p),1),(h(b),-1)])
                continue
            at=[f for f in mid(p,b) if rk[f]==rk[p]+1]
            if delta==2:
                add([(h(f),1) for f in at]+[(h(b),-1),(h(p),1-len(at))])
                continue
            ids=list(range(nv,nv+len(at)));nv+=len(at)
            sm=[(j,1) for j in ids]+[(h(p),1),(h(b),-1)]
            add(sm);add([(j,-v) for j,v in sm])
            for f in mid(p,b):
                add([(h(f),1),(h(p),-1)]+[(j,-1) for a,j in zip(at,ids) if sub(a,f)])
    for c in pencilcuts():add([(h(f),-v) for f,v in c],-1)
    B=coo_matrix((dd,(rr,cc)),shape=(len(bb),nv),dtype=np.int64).tocsr()
    B.sum_duplicates();B.eliminate_zeros()
    return B,np.array(bb,dtype=np.int64)

# Given floating-point LP prices, round them to *integer* multipliers;
# price all residual coefficients against the variable box using integers.
# The resulting upper bound is valid regardless of solver tolerances.
def upper(B,b,l,u,obj,ans,S=10000):
    mu=np.maximum(0,np.rint(-S*ans.ineqlin.marginals)).astype(np.int64)
    rem=obj*S-B.T@mu
    # Explicit bound prevents int64 wraparound from giving a false cut.
    assert max(abs(mu),default=0)<10**8 and max(abs(rem),default=0)<10**10
    return (int(b@mu)+int(np.maximum(rem*l,rem*u).sum()))//S

def qlb(l,u):
    lo={f:int(l[i]) for i,f in enumerate(V)};hi={f:int(u[i]) for i,f in enumerate(V)}
    tri=lambda x:x*(x-1)//2
    q=35-sum(comb(hi[h],4) for h in H)
    for r in R:
        s=[h for h in H if sub(r,h)]
        cost=[0]*3
        for i in range(3,hi[r]+1):
            cost.append(cost[-1]+comb(i-1,2)*(sum(lo[h] for h in s)-7+i*(1-len(s))))
        q+=min(cost[lo[r]:hi[r]+1])
    for f in L:
        rs=[r for r in R if sub(f,r)]
        hs=[h for h in H if sub(f,h)]
        cost=[0,0]
        for i in range(2,hi[f]+1):
            a=2-8+i*(1-len(rs))
            top=max(tri(a+sum(z[r] for r in rs)) for z in (lo,hi))
            for h in hs:
                rh=[r for r in rs if sub(r,h)];b=i*(len(rh)-1)
                m=lo[h]-sum(hi[r] for r in rh)+b;M=hi[h]-sum(lo[r] for r in rh)+b
                top-=0 if m<=1 and M>=0 else min(tri(m),tri(M))
            cost.append(cost[-1]-(i-1)*top)
        q+=min(cost[lo[f]:hi[f]+1])
    return q
'''
p=Path("kv4_lp_fano.py")
if p.exists(): assert p.read_text()==src
else:p.write_text(src)
exec(compile(src,str(p),"exec"))
start=time.monotonic()
B,b=model(); N=B.shape[1]; print("LP rows, variables, nonzeros",*B.shape,B.nnz,flush=True)
cs=list(cases())
# Diagnose against the first feasible orbit of each type. Optimize every
# individual height in both directions, with an exact certificate for every
# domain reduction. Repeat after integer rounding.
done=set()
for rs,hs,t in cs:
    typ=tuple(sorted(hs))
    if typ in done:continue
    l,u=bounds((rs,hs,t))
    l=np.r_[l,np.zeros(N-n,dtype=np.int64)]
    u=np.r_[u,np.full(N-n,8,dtype=np.int64)]
    def sol(obj):return linprog(-obj,A_ub=B,b_ub=b,bounds=np.stack((l,u),axis=1),method="highs-ds")
    obj=np.zeros(N,dtype=np.int64)
    if not sol(obj).success:continue
    before=qlb(l,u);rounds=[]
    impossible=False
    for rep in range(4):
        old=(l.copy(),u.copy())
        for j in range(n):
            if l[j]==u[j]:continue
            for sign in (-1,1):
                obj[j]=sign
                ans=sol(obj)
                if not ans.success:
                    assert ans.status==2
                    impossible=True;break
                k=upper(B,b,l,u,obj,ans)
                if sign==1:u[j]=min(u[j],k)
                else:l[j]=max(l[j],-k)
                obj[j]=0
                if l[j]>u[j]:impossible=True;break
            if impossible:break
        if impossible:break
        rounds.append((int(np.sum(u[:n]-l[:n])),qlb(l,u)))
        if np.array_equal(old[0],l) and np.array_equal(old[1],u):break
    print("sample",tuple(map(name,rs)),hs,name(t),"raw Q bound",before,
          "rounds",rounds,"infeasible during probing",impossible,flush=True)
    if not impossible:
        for level,z in zip((L,R,H),(2,3,4)):
            print(" rank",rk[level[0]],"Q-relevant height domains",
                  sorted(Counter((int(l[idx[f]]),int(u[idx[f]])) for f in level if u[idx[f]]>=z).items()),flush=True)
        done.add(typ)
    if len(done)==2 or time.monotonic()-start>210:break
print("seconds",round(time.monotonic()-start,1),flush=True)
```

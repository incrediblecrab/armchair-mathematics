```python
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
import time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, hstack, vstack, eye
warnings.filterwarnings("ignore",category=OptimizeWarning)
start=time.monotonic()
E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
legs=[17<<i for i in range(4)]
X=85
Q=[i|j for i,j in combinations(legs,2) if i|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H
inc={l:[h for h in H if sub(l,h)] for l in L}
ed={h:[l for l in L if sub(l,h)] for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

# On [p,E] the mandatory weights give a rank-three legal stone game:
# a'=12-sum b_pq, d_H=c_H-sum_{q in H-p} b_pq. In particular every
# two d's sum to <=a', by either packing or the shared-point line budget.
# At each q the incident d's form an integer knapsack of capacity a'.
# For nonnegative profit f, sum_H d_H*f(d_H) <= a' * knapsack(f,a'):
# multiply each demand by its profit, sum, and charge to residual weights.
@lru_cache(None)
def hist(a,n,t):
    profits=[tuple(int(i>=k) for i in range(1,t+1)) for k in range(1,t+1)]
    profits += [tuple(i**k for i in range(1,t+1)) for k in [1,2]]
    profits += [tuple((i*z)//den for i in range(1,t+1))
                for den in range(2,a+1) for z in range(1,den)]
    test=[]
    for f in set(profits):
        dp=[0]*(a+1)
        for j in range(1,a+1):
            dp[j]=max([0]+[f[i-1]+dp[j-i] for i in range(1,min(t,j)+1)])
        test.append(([i*v for i,v in enumerate(f,1)],a*dp[a]))
    sets=set()
    def rec(i,left,sq,ss,c2,bs):
        if not i:
            if sq<a*a and a>=2 and c2>comb(a-1,2):return
            if sq<a*a and a==1 and c2:return
            ns=tuple(reversed(bs))
            if any(sum(w*x for w,x in zip(f,ns))>z for f,z in test):return
            sets.add(tuple(sum(ns[k:]) for k in range(t)))
            return
        mx=min(left,(a*a-sq)//(i*i),(7*a-2*ss)//(2*i))
        if i>a:mx=0
        if bs and any(j and t-k+i>a for k,j in enumerate(bs)):mx=0
        if 2*i>a:mx=min(mx,1)
        for z in range(mx+1):
            rec(i-1,left-z,sq+z*i*i,ss+z*i,c2+z*comb(i,2),bs+(z,))
    rec(t,n,0,0,0,())
    # Tail-count inequalities only require maximal profiles. Immediate
    # domination removal is enough and needs no convex-hull arithmetic.
    return tuple(s for s in sets if not any(s[:i]+(s[i]+1,)+s[i+1:] in sets for i in range(t)))

def price(t,A,B,T=0,branch=()):
    lo={g:0 for g in G};hi={g:t if g in H else t//2 for g in G}
    lo[A]=hi[A]=B
    if T:lo[T]=hi[T]=t
    for g,a,b in branch:lo[g]=max(lo[g],a);hi[g]=min(hi[g],b)
    for h in inc[A]:
        lo[h]=max(lo[h],B)
        for j in ed[h]:
            if j!=A:hi[j]=min(hi[j],t-B)
    # Packing with a prescribed plane applies even when it meets a
    # second flat in a line of nonzero height.
    if T:
        for g in G:
            if sub(g,T):continue
            u=g&T
            if u in L:hi[g]=min(hi[g],12-t+hi[u])
            else:hi[g]=min(hi[g],12-t)
    if any(lo[g]>hi[g] for g in G):return 10000
    stab=[f for f in autos if all(lo[f[g]]==lo[g] and hi[f[g]]==hi[g] for g in G)]
    @lru_cache(None)
    def orb(*gs):return min(tuple(f[g] for g in gs) for f in stab)
    def groups(seq):return Counter(orb(g)[0] for g in seq).items()
    maps={};rhs=[];eqs=[]
    def row(k,target=0,eq=False):
        if k not in maps:maps[k]=len(rhs);rhs.append(target);eqs.append(eq)
        return maps[k]
    vol=row(("V",),1-1728);tall=row(("T",),1);supp=row(("X",),1)
    @lru_cache(None)
    def w(u,g):return row(("w",*orb(u,g)))
    @lru_cache(None)
    def delta(l,b):return row(("d",*orb(l),b))
    @lru_cache(None)
    def match(l,h,b):return row(("m",*orb(l,h),b),eq=True)
    @lru_cache(None)
    def pt(p,l,b):return row(("p",*orb(p,l),b),eq=True)
    @lru_cache(None)
    def ap(p,a):return row(("ap",*orb(p),a),eq=True)
    @lru_cache(None)
    def tail(p,j):return row(("tail",*orb(p),j))
    obj=[];rr=[];cc=[];dd=[];blocks=[];labels=[]
    def col(v,items,label=None):
        j=len(obj);obj.append(v);labels.append(label)
        for i,k in items:
            if k:rr.append(i);cc.append(j);dd.append(k)
    def finish(i,n):
        if i==len(obj):return False
        blocks.append((i,len(obj),n));return True
    for l,n in groups(L):
        i=len(obj);m=len(inc[l])-1
        for b in range(lo[l],hi[l]+1):
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),
                (supp,int(b>0 and sub(l,X)))]
            st.extend((w(u,l),-b) for u in (0,)+pts(l))
            st.extend((match(l,h,b),-1) for h in inc[l])
            st.extend((pt(p,l,b),-1) for p in pts(l))
            col((-11-m*b)*comb(b,2)+m*comb(b,3),st,(l,b))
        if not finish(i,n):return 10000
    for h,n in groups(H):
        i=len(obj);es=ed[h]
        stars={p:[j for j,l in enumerate(es) if l&p] for p in pts(h)}
        dis=[(j,k) for j,k in combinations(range(len(es)),2) if not es[j]&es[k]]
        perm={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in v)<bs for v in perm):continue
            sums={p:sum(bs[j] for j in ix) for p,ix in stars.items()}
            cmin=max([lo[h],*sums.values()]+[bs[j]+bs[k] for j,k in dis])
            con=[(match(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(cmin,hi[h]+1):
                st=con+[(w(u,h),-c) for u in (0,)+pts(h)]+[(r,-c) for r in dr]
                st.extend([(vol,-c**3+3*c*sum(b*b for b in bs)),(tall,int(t==c)),
                           (supp,int(c>0 and sub(h,X)))])
                st.extend((tail(p,j),-1) for p,v in sums.items() for j in range(1,c-v+1))
                col(-comb(c,3)+c*sum(comb(b,2) for b in bs),st,(h,c))
        if not finish(i,n):return 10000
    for p,n in groups(pts(E)):
        i=len(obj);es=[l for l in L if p&l];aps=set()
        gr=[([j for j,l in enumerate(es) if sub(l,h)],hi[h]) for h in H if h&p]
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            a=12-sum(bs)
            if a<0 or any(sum(bs[j] for j in ix)>cap for ix,cap in gr):continue
            aps.add(a)
            col(0,[(pt(p,l,b),1) for l,b in zip(es,bs)]+[(ap(p,a),1)])
        if not finish(i,n):return 10000
        i=len(obj)
        for a in aps:
            for z in hist(a,len(gr),t):
                col(0,[(ap(p,a),-1)]+[(tail(p,j),v) for j,v in enumerate(z,1) if v])
        if not finish(i,n):return 10000
    for u,n in groups((0,)+pts(E)):
        i=len(obj)
        for q in pts(E^u):col(0,[(w(u,g),1) for g in G if sub(u,g) and g&q])
        finish(i,12*n)
    R=len(rhs);N=len(obj)
    for j,(a,b,n) in enumerate(blocks):
        rr.extend([R+j]*(b-a));cc.extend(range(a,b));dd.extend([1]*(b-a))
    M=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqs);ge=np.flatnonzero(~np.array(eqs));er=np.r_[eq,np.arange(R,M.shape[0])]
    rhs=np.array(rhs+[n for a,b,n in blocks],dtype=np.int64);obj=np.array(obj,dtype=np.int64)
    na=len(ge);ne=len(eq)
    M1=hstack([-M[ge],-eye(na),coo_matrix((na,2*ne))],format='csr')
    Id=vstack([eye(ne),coo_matrix((len(blocks),ne))],format="csr")
    M2=hstack([M[er],coo_matrix((len(er),na)),Id,-Id],format="csr")
    sol=linprog(np.r_[obj,np.full(na+2*ne,500)],A_ub=M1,b_ub=-rhs[ge],A_eq=M2,b_eq=rhs[er],
                bounds=(0,None),method="highs",options={"threads":1,"time_limit":5})
    if not sol.success:return None
    den=10**6;y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:ne]).astype(np.int64)
    assert max(abs(int(i)) for i in y)*int(np.asarray(abs(M[:R]).sum(axis=0)).max())<2**60
    net=den*obj-M[:R].T@y
    total=165*den+sum(int(z)*int(k) for z,k in zip(y,rhs))
    total+=sum(n*int(net[a:b].min()) for a,b,n in blocks)
    bound=-((-total)//den)
    if bound>=0:return bound
    marg=defaultdict(Counter)
    for k,z in zip(labels,sol.x):
        if k is not None and z>1e-8:marg[k[0]][k[1]]+=z
    # Reporting the most variable marginal is diagnostic only.
    vbest=(0,None)
    for g,histogram in marg.items():
        mass=sum(histogram.values())
        for s in range(lo[g]+1,hi[g]+1):
            p=sum(z for b,z in histogram.items() if b>=s)/mass
            score=p*(1-p)*(hi[g]-lo[g])**2
            if score>vbest[0]:vbest=(score,(g,s))
    return (bound,vbest[1])

t=6
heavyreps=sorted({min(f[l] for f in autos) for l in L})
todo=[]
for B in (5,6):
    for A in heavyreps:
        v=price(t,A,B)
        print("height 6, sole heavy (mask,height)",(A,B),"exact bound / branch",v,flush=True)
        if isinstance(v,tuple):todo.append((A,B,(),v[1]))
cases=Counter();q=0
while q<len(todo) and time.monotonic()-start<257:
    A,B,br,(g,s)=todo[q];q+=1
    for arg in ((g,0,s-1),(g,s,t)):
        branch=br+(arg,)
        v=price(t,A,B,branch=branch)
        if isinstance(v,tuple) and v[1] is not None:todo.append((A,B,branch,v[1]))
        cases[(len(branch),"excluded" if isinstance(v,int) and v>=0 else "open")]+=1
    if q<=10 or q%25==0:print("node",q,"branch",br+((g,s),),"tally",dict(cases),flush=True)
print("expanded",q,"queued unexplored",len(todo)-q,"tally",dict(cases))
```

```python
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import tempfile, subprocess, ctypes, time, warnings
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
fl=[0,*pts(E),*G,E]
inc={l:[h for h in H if sub(l,h)] for l in L}
ed={h:[l for l in L if sub(l,h)] for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

# Interval packing propagation also at nonzero lower flats. This is
# important when the plane and two heavy lines meet at different points.
cuts=set()
for u in fl:
    for g in fl:
        if u==g or not sub(u,g):continue
        cuts.add((g,u,()))
        ss=[s for s in G if u!=s!=g and sub(u,s) and sub(s,g)]
        def grow(pos,used,a):
            for i in range(pos,len(ss)):
                s=ss[i]
                if (s^u)&used:continue
                ar=a+(s,)
                cuts.add((g,u,ar))
                grow(i+1,used|(s^u),ar)
        grow(0,0,())
ct=ctypes
tmp=tempfile.TemporaryDirectory()
d=Path(tmp.name)
(d/"bounds.cc").write_text(r'''
#include <algorithm>
#include <vector>
using namespace std;
struct R{int g,u,n,s[8];};
vector<R> rs;
extern "C" void init(const int *data,int n){
 while(n--){R r{};r.g=*data++;r.u=*data++;r.n=*data++;
 for(int i=0;i<r.n;i++)r.s[i]=*data++;rs.push_back(r);}
}
extern "C" int prop(int *a,int *b){
 bool ch=true;
 while(ch){ch=false;for(auto&r:rs){
   int g=r.g,u=r.u,n=r.n;
   auto lower=[&](int i,int x){if(x>a[i]){a[i]=x;ch=true;}};
   auto upper=[&](int i,int x){if(x<b[i]){b[i]=x;ch=true;}};
   if(n==0){lower(g,a[u]);upper(u,b[g]);if(a[g]>b[g]||a[u]>b[u])return 0;continue;}
   int sum=0;for(int i=0;i<n;i++)sum+=a[r.s[i]];
   int spare=b[g]+(n-1)*b[u]-sum;if(spare<0)return 0;
   lower(g,b[g]-spare);
   if(n>1)lower(u,b[u]-spare/(n-1));
   for(int i=0;i<n;i++)upper(r.s[i],a[r.s[i]]+spare);
 }}
 return 1;
}
''')
subprocess.run(["c++","-O3","-shared","-fPIC",str(d/"bounds.cc"),"-o",str(d/"b.so")],check=True)
lib=ct.CDLL(str(d/"b.so"))
ip=ct.POINTER(ct.c_int); ar=ct.c_int*256
lib.prop.argtypes=(ip,ip);lib.init.argtypes=(ip,ct.c_int)
data=[v for g,u,a in cuts for v in (g,u,len(a),*a)]
lib.init((ct.c_int*len(data))(*data),len(cuts))
def propagate(t,key,T=0,probe=True):
    lo=ar();hi=ar();lo[E]=hi[E]=12
    for g in G:hi[g]=t if g in H else t//2
    for l,b in key:lo[l]=hi[l]=b
    if T:lo[T]=hi[T]=t
    if not lib.prop(lo,hi):return None
    if probe:
        # Exact failed-literal shaving, at both ends of each domain.
        # Only bounds proved impossible by integer propagation are removed.
        for _ in range(3):
            change=False
            for g in G:
                for top in (True,False):
                    while lo[g]<hi[g]:
                        a=ar(*lo);b=ar(*hi)
                        if top:a[g]=b[g]
                        else:b[g]=a[g]
                        if lib.prop(a,b):break
                        if top:hi[g]-=1
                        else:lo[g]+=1
                        change=True
                        if not lib.prop(lo,hi):return None
            if not change:break
    return lo,hi

def cases(t):
    unresolved={5:{(5,5),(5,4),(5,4,3),(4,4,4)},
                6:{(4,4),(4,4,4),(5,),(5,4),(5,5),(6,),(6,4),(6,5)}}[t]
    seen=set();res=[]
    for typ in sorted(unresolved,key=lambda x:(-sum(x),x)):
        for ls in permutations(L,len(typ)):
            if any(l&j or any(sub(j,h) for h in inc[l]) for l,j in combinations(ls,2)):continue
            k=tuple(sorted(zip(ls,typ)))
            if k in seen:continue
            seen.update(tuple(sorted((f[l],b) for l,b in k)) for f in autos)
            res.append(k)
    return res

def price(t,key,T=0):
    D=propagate(t,key,T)
    if D is None:return 10000
    lo,hi=D
    if not any(hi[h]==t for h in H):return 10000
    stab=[f for f in autos if (not T or f[T]==T) and
          all(lo[f[g]]==lo[g] and hi[f[g]]==hi[g] for g in G)]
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
    def point(p,l,b):return row(("p",*orb(p,l),b),eq=True)
    @lru_cache(None)
    def square(p):return row(("sq",*orb(p)))
    obj=[];rr=[];cc=[];dd=[];blocks=[]
    def col(p,items):
        j=len(obj);obj.append(p)
        for i,v in items:
            if v:rr.append(i);cc.append(j);dd.append(v)
    def finish(a,n):
        if a==len(obj):return False
        blocks.append((a,len(obj),n));return True
    for l,n in groups(L):
        a=len(obj);m=len(inc[l])-1
        for b in range(lo[l],hi[l]+1):
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),(supp,int(b>0 and sub(l,X)))]
            st.extend((w(u,l),-b) for u in (0,)+pts(l))
            st.extend((match(l,h,b),-1) for h in inc[l])
            st.extend((point(p,l,b),-1) for p in pts(l))
            col((-11-m*b)*comb(b,2)+m*comb(b,3),st)
        finish(a,n)
    for h,n in groups(H):
        a=len(obj);es=ed[h]
        stars={p:[i for i,l in enumerate(es) if l&p] for p in pts(h)}
        dis=[(i,j) for i,j in combinations(range(len(es)),2) if not es[i]&es[j]]
        perm={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in v)<bs for v in perm):continue
            sums={p:sum(bs[i] for i in ix) for p,ix in stars.items()}
            cmin=max([lo[h],*sums.values()]+[bs[i]+bs[j] for i,j in dis])
            con=[(match(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(cmin,hi[h]+1):
                st=con+[(w(u,h),-c) for u in (0,)+pts(h)]+[(r,-c) for r in dr]
                st.extend([(vol,-c**3+3*c*sum(b*b for b in bs)),(tall,int(t==c)),
                           (supp,int(c>0 and sub(h,X)))])
                st.extend((square(p),-(c-s)**2) for p,s in sums.items())
                col(-comb(c,3)+c*sum(comb(b,2) for b in bs),st)
        if not finish(a,n):return 10000
    # On [p,E], a'=12-sum b_pq, b'_h=c_h-sum_{q in h-p} b_pq.
    # Subtract mandatory point weights. Residual plane demands are b'_h,
    # and sum_{h containing q} b'_h<=a' by delta_{pq}>=0.
    # Multiplication by the demands and summing gives sum b'^2<=a'^2.
    for p,n in groups(pts(E)):
        a=len(obj);es=[l for l in L if p&l]
        gr=[([i for i,l in enumerate(es) if sub(l,h)],hi[h]) for h in H if h&p]
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            ap=12-sum(bs)
            if ap<0 or any(sum(bs[i] for i in ix)>cap for ix,cap in gr):continue
            col(0,[(point(p,l,b),1) for l,b in zip(es,bs)]+[(square(p),ap*ap)])
        if not finish(a,n):return 10000
    for u,n in groups((0,)+pts(E)):
        a=len(obj)
        for q in pts(E^u):col(0,[(w(u,g),1) for g in G if sub(u,g) and g&q])
        finish(a,12*n)
    R=len(rhs);N=len(obj)
    for j,(a,b,n) in enumerate(blocks):
        rr.extend([R+j]*(b-a));cc.extend(range(a,b));dd.extend([1]*(b-a))
    A=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqs);ge=np.flatnonzero(~np.array(eqs))
    er=np.r_[eq,np.arange(R,A.shape[0])]
    rhs=np.array(rhs+[n for a,b,n in blocks],dtype=np.int64)
    obj=np.array(obj,dtype=np.int64)
    # Elastic non-block constraints ensure a numerical dual exists even
    # for infeasible slices. Certify the result on original columns only.
    na=len(ge);ne=len(eq)
    A1=hstack([-A[ge],-eye(na),coo_matrix((na,2*ne))],format='csr')
    Id=vstack([eye(ne),coo_matrix((len(blocks),ne))],format="csr")
    A2=hstack([A[er],coo_matrix((len(er),na)),Id,-Id],format="csr")
    sol=linprog(np.r_[obj,np.full(na+2*ne,500)],A_ub=A1,b_ub=-rhs[ge],A_eq=A2,b_eq=rhs[er],
                bounds=(0,None),method="highs",options={"threads":1,"time_limit":3})
    if not sol.success:return None
    den=10**6;y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:ne]).astype(np.int64)
    assert max(abs(int(i)) for i in y)*int(np.asarray(abs(A[:R]).sum(axis=0)).max())<2**60
    net=den*obj-A[:R].T@y
    total=165*den+sum(int(z)*int(k) for z,k in zip(y,rhs))
    total+=sum(n*int(net[a:b].min()) for a,b,n in blocks)
    return -((-total)//den)

open_cases=[]
for t in (5,6):
    cs=cases(t);by=defaultdict(list)
    for i,k in enumerate(cs):
        if time.monotonic()-start>200:break
        v=price(t,k)
        by[tuple(sorted((b for l,b in k),reverse=True))].append(v)
        if v is None or v<0:open_cases.append((t,k))
    print("height",t,"revisited",sum(map(len,by.values())),"of",len(cs),
          "(heavy heights, count, certified nonnegative, minimum bound)",
          [(k,len(z),sum(i is not None and i>=0 for i in z),min((i for i in z if i is not None),default=None))
           for k,z in sorted(by.items())],flush=True)

# For an unresolved heavy matching, actually split by a tallest plane,
# using its stabilizer under all height-preserving automorphisms.
for t,k in open_cases:
    if time.monotonic()-start>268:break
    fixed=dict(k)
    stab=[f for f in autos if all(fixed.get(f[l])==b for l,b in k)]
    ts=sorted({min(f[h] for f in stab) for h in H})
    vals=[]
    for T in ts:
        if time.monotonic()-start>268:break
        vals.append((T,price(t,k,T)))
    print("height",t,"heavy",k,"tallest splits",len(vals),"/",len(ts),
          "open",[(T,v) for T,v in vals if v is None or v<0],flush=True)
tmp.cleanup()
```

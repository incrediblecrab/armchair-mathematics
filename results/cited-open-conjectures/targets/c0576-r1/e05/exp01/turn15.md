```python
from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import tempfile, subprocess, ctypes as ct, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, hstack, vstack, eye
warnings.filterwarnings("ignore",category=OptimizeWarning)
start=time.monotonic()
E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;fl=[0,*pts(E),*G,E];X=85
inc={l:[h for h in H if sub(l,h)] for l in L};ed={h:[l for l in L if sub(l,h)] for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

tmp=tempfile.TemporaryDirectory();d=Path(tmp.name)
(d/"prop.cc").write_text(r'''
#include <algorithm>
#include <vector>
#include <cstring>
using namespace std;
struct R{int g,u,n,s[8];};vector<R>rs;
extern "C" void init(const int *v,int n){
 while(n--){R r{};r.g=*v++;r.u=*v++;r.n=*v++;for(int i=0;i<r.n;i++)r.s[i]=*v++;rs.push_back(r);}}
extern "C" int prop(int*a,int*b){
 bool ch=true;
 while(ch){ch=false;for(auto&r:rs){int n=r.n,g=r.g,u=r.u;
 if(!n){if(a[u]>b[g]||a[u]>b[u]||a[g]>b[g])return 0;if(a[g]<a[u])a[g]=a[u],ch=true;
 if(b[u]>b[g])b[u]=b[g],ch=true;continue;}
 int s=0;for(int i=0;i<n;i++)s+=a[r.s[i]];
 int z=b[g]+(n-1)*b[u]-s;if(z<0)return 0;
 if(a[g]<b[g]-z)a[g]=b[g]-z,ch=true;
 if(n>1&&a[u]<b[u]-z/(n-1))a[u]=b[u]-z/(n-1),ch=true;
 for(int i=0;i<n;i++){int j=r.s[i];if(b[j]>a[j]+z)b[j]=a[j]+z,ch=true;}
 }}return 1;}
''')
subprocess.run(["c++","-shared","-fPIC","-O3",str(d/"prop.cc"),"-o",str(d/"p.so")],check=True)
lib=ct.CDLL(str(d/"p.so"));ip=ct.POINTER(ct.c_int);arr=ct.c_int*256
lib.prop.argtypes=(ip,ip);lib.init.argtypes=(ip,ct.c_int)
data=[];ncut=0
for u in fl:
    for g in fl:
        if u==g or not sub(u,g):continue
        ss=[s for s in G if u!=s!=g and sub(u,s) and sub(s,g)]
        def grow(pos,used,a):
            global ncut
            data.extend((g,u,len(a),*a));ncut+=1
            for i in range(pos,len(ss)):
                s=ss[i]
                if not ((s^u)&used):grow(i+1,used|(s^u),a+(s,))
        grow(0,0,())
lib.init((ct.c_int*len(data))(*data),ncut)

def run(A,B,limit):
    lo=arr();hi=arr();lo[E]=hi[E]=12
    for h in H:hi[h]=6
    for l in L:hi[l]=3
    lo[A]=hi[A]=B
    assert lib.prop(lo,hi)
    others=[h for h in H if h not in inc[A]]
    stab=[f for f in autos if f[A]==A]
    # Enumerate actual simultaneous sixes, not envelopes permitting
    # their convex mixtures. Fixing both positive and negative literals
    # makes the bound depend on all the induced lower line heights.
    layers=[{()}]
    while layers[-1]:
        nex=set()
        for s in layers[-1]:
            a,b=arr(*lo),arr(*hi)
            for h in s:a[h]=6
            assert lib.prop(a,b)
            for h in others:
                if h in s or b[h]<6:continue
                key=min(tuple(sorted(f[x] for x in (*s,h))) for f in stab)
                if key in nex:continue
                u,v=arr(*a),arr(*b);u[h]=6
                if lib.prop(u,v):nex.add(key)
        layers.append(nex)
    print("sole heavy",A,B,"simultaneous nonpencil c=6 set orbits by size",
          list(map(len,layers[:-1])),flush=True)
    maps={};rhs=[];eqs=[]
    def row(k,v=0,eq=False):
        if k not in maps:maps[k]=len(rhs);rhs.append(v);eqs.append(eq)
        return maps[k]
    vol=row(("V",),-1727);tall=row(("T",),1);supp=row(("X",),1)
    @lru_cache(None)
    def w(u,g):return row(("w",u,g))
    @lru_cache(None)
    def delta(l,b):return row(("d",l,b))
    @lru_cache(None)
    def match(l,h,b):return row(("m",l,h,b),eq=True)
    obj=[];rr=[];cc=[];dd=[];blocks=[];checks=[]
    def col(v,items,conditions):
        j=len(obj);obj.append(v);checks.append(conditions)
        for i,k in items:
            if k:rr.append(i);cc.append(j);dd.append(k)
    def finish(i,n):
        assert i<len(obj)
        blocks.append((i,len(obj),n))
    for l in L:
        a=len(obj);m=len(inc[l])-1
        for b in range(lo[l],hi[l]+1):
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),(supp,int(b>0 and sub(l,X)))]
            st.extend((w(u,l),-b) for u in (0,)+pts(l))
            st.extend((match(l,h,b),-1) for h in inc[l])
            col((-11-m*b)*comb(b,2)+m*comb(b,3),st,[(l,b)])
        finish(a,1)
    for h in H:
        a=len(obj);es=ed[h]
        stars=[[j for j,l in enumerate(es) if l&p] for p in pts(h)]
        dis=[(j,k) for j,k in combinations(range(len(es)),2) if not es[j]&es[k]]
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            low=max([lo[h]]+[sum(bs[j] for j in ix) for ix in stars]+[bs[j]+bs[k] for j,k in dis])
            con=[(match(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(low,hi[h]+1):
                st=con+[(w(u,h),-c) for u in (0,)+pts(h)]+[(r,-c) for r in dr]
                st.extend([(vol,-c**3+3*c*sum(b*b for b in bs)),(tall,int(6==c)),
                           (supp,int(c>0 and sub(h,X)))])
                col(-comb(c,3)+c*sum(comb(b,2) for b in bs),st,[(h,c),*zip(es,bs)])
        finish(a,1)
    for u in (0,)+pts(E):
        a=len(obj)
        for q in pts(E^u):col(0,[(w(u,g),1) for g in G if sub(u,g) and g&q],[])
        finish(a,12)
    R=len(rhs);N=len(obj)
    for j,(a,b,n) in enumerate(blocks):
        rr.extend([R+j]*(b-a));cc.extend(range(a,b));dd.extend([1]*(b-a))
    M=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqs);ge=np.flatnonzero(~np.array(eqs));er=np.r_[eq,np.arange(R,M.shape[0])]
    rhs=np.array(rhs+[n for a,b,n in blocks],dtype=np.int64);obj=np.array(obj,dtype=np.int64)
    GG=-M[ge].tocsc();EE=M[er].tocsc();nr,nq=len(ge),len(eq)
    Id=vstack([eye(nq),coo_matrix((len(blocks),nq))],format='csr')
    gidx=np.zeros((N,7),dtype=np.uint8);vval=np.zeros_like(gidx)
    for i,conditions in enumerate(checks):
        for j,(g,v) in enumerate(conditions):gidx[i,j]=g;vval[i,j]=v
    idx0=np.array([a for a,b,n in blocks]);mult=np.array([n for a,b,n in blocks],dtype=np.int64)
    empty=10**14;den=10**6;memory=[]
    def price(a,b):
        aa=np.ctypeslib.as_array(a);bb=np.ctypeslib.as_array(b)
        mask=((aa[gidx]<=vval)&(vval<=bb[gidx])).all(axis=1)
        if not np.all(np.maximum.reduceat(mask,idx0)):return 10000
        def exact(net,const):
            scores=np.minimum.reduceat(np.where(mask,net,empty),idx0)
            return -((-(const+int(mult@scores)))//den)
        for i in range(len(memory)-1,-1,-1):
            v=exact(*memory[i])
            if v>=0:
                memory.append(memory.pop(i))
                return v
        opt={"threads":1,"time_limit":3}
        gm=GG[:,mask];em=EE[:,mask];co=obj[mask]
        sol=linprog(co,A_ub=gm,b_ub=-rhs[ge],A_eq=em,b_eq=rhs[er],bounds=(0,None),method="highs",options=opt)
        if not sol.success:
            ga=hstack([gm,-eye(nr),coo_matrix((nr,2*nq))],format="csr")
            ea=hstack([em,coo_matrix((len(er),nr)),Id,-Id],format="csr")
            sol=linprog(np.r_[co,np.full(nr+2*nq,500)],A_ub=ga,b_ub=-rhs[ge],A_eq=ea,b_eq=rhs[er],
                        bounds=(0,None),method="highs",options=opt)
        if not sol.success:return None
        y=np.zeros(R,dtype=np.int64)
        y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
        y[eq]=np.rint(den*sol.eqlin.marginals[:len(eq)]).astype(np.int64)
        assert max(abs(int(i)) for i in y)*int(np.asarray(abs(M[:R]).sum(axis=0)).max())<2**53
        net=den*obj-M[:R].T@y;const=165*den+int(y@rhs[:R])
        value=exact(net,const)
        if value>=0:
            memory.append((net,const))
            if len(memory)>32:memory.pop(0)
        return value
    for k in reversed(range(len(layers)-1)):
        cnt=Counter();left=[]
        for s in sorted(layers[k]):
            if time.monotonic()>limit:break
            a,b=arr(*lo),arr(*hi)
            for h in others:
                if h in s:a[h]=6
                else:b[h]=min(b[h],5)
            v=price(a,b) if lib.prop(a,b) else 10000
            cnt["excluded" if v is not None and v>=0 else "open"]+=1
            if (v is None or v<0) and len(left)<3:left.append((s,v))
        if cnt:print("  number of optional sixes",k,"/",len(layers[k]),dict(cnt),"open examples",left,flush=True)
for B in (6,5):
    for A in (34,17,10,5,3):
        if time.monotonic()-start>257:break
        run(A,B,min(start+264,time.monotonic()+24))
tmp.cleanup()
```

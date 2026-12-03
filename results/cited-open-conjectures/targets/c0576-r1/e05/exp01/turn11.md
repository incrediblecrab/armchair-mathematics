```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import tempfile, subprocess, ctypes as ct, time, warnings
import networkx as nx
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
 if(!n){if(a[u]>b[g])return 0;if(a[g]<a[u])a[g]=a[u],ch=true;
 if(b[u]>b[g])b[u]=b[g],ch=true;continue;}
 int s=0;for(int i=0;i<n;i++)s+=a[r.s[i]];
 int z=b[g]+(n-1)*b[u]-s;if(z<0)return 0;
 if(a[g]<b[g]-z)a[g]=b[g]-z,ch=true;
 if(n>1&&a[u]<b[u]-z/(n-1))a[u]=b[u]-z/(n-1),ch=true;
 for(int i=0;i<n;i++){int j=r.s[i];if(b[j]>a[j]+z)b[j]=a[j]+z,ch=true;}
 }}return 1;}
extern "C" int test(int*a,int*b,int g,int x,int h,int y){
 int l[256],u[256];memcpy(l,a,sizeof l);memcpy(u,b,sizeof u);
 l[g]=max(l[g],x);l[h]=max(l[h],y);return prop(l,u);}
''')
subprocess.run(["c++","-shared","-fPIC","-O3",str(d/"prop.cc"),"-o",str(d/"p.so")],check=True)
lib=ct.CDLL(str(d/"p.so"));ip=ct.POINTER(ct.c_int);arr=ct.c_int*256
lib.prop.argtypes=(ip,ip);lib.test.argtypes=(ip,ip,*[ct.c_int]*4);lib.init.argtypes=(ip,ct.c_int)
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
print("exact packing rows",ncut,flush=True)

def run(A,B,t=6):
    lo=arr();hi=arr();lo[E]=hi[E]=12
    for h in H:hi[h]=t
    for l in L:hi[l]=t//2
    lo[A]=hi[A]=B
    assert lib.prop(lo,hi)
    stab=[f for f in autos if f[A]==A]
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
    obj=[];rr=[];cc=[];dd=[];blocks=[]
    def col(v,items):
        j=len(obj);obj.append(v)
        for i,k in items:
            if k:rr.append(i);cc.append(j);dd.append(k)
    def finish(i,n):
        assert i<len(obj)
        blocks.append((i,len(obj),n))
    @lru_cache(None)
    def possible(g,x,h,y):
        gg,hh=orb(g,h)
        return bool(lib.test(lo,hi,gg,x,hh,y))
    @lru_cache(None)
    def compat(g,x,h,y):
        return possible(*min((orb(g,h)[0],x,orb(g,h)[1],y),
                             (orb(h,g)[0],y,orb(h,g)[1],x)))
    gates={g:[] for g in G};configs=[]
    # Each integral vector chooses a compatible configuration at each
    # threshold. Demand marginals must fit into its downward closure.
    for j in range(2,t+1):
        active=[g for g in G if lo[g]<j<=hi[g]]
        graph=nx.Graph();graph.add_nodes_from(active)
        for g,h in combinations(active,2):
            if compat(g,j,h,j):graph.add_edge(g,h)
        if not active:continue
        maximal=list(nx.find_cliques(graph))
        group=Counter(orb(g)[0] for g in active)
        coords={g:row(("config",j,g)) for g in group}
        for g in active:gates[g].append((j,coords[orb(g)[0]]))
        vectors={tuple(Counter(orb(g)[0] for g in s)[g] for g in group) for s in maximal}
        a=len(obj)
        for v in vectors:col(0,list(zip(coords.values(),v)))
        finish(a,1);configs.append((j,len(maximal),len(vectors),max(map(len,maximal))))
    # Mixed thresholds: incompatible events define clique cuts. Keep
    # only maximal conflict cliques; quotient their coefficients under
    # the heavy-line stabilizer. Dropping any rows here is safe.
    active=[(g,j) for g in G for j in range(max(2,lo[g]+1),hi[g]+1)]
    graph=nx.Graph();graph.add_nodes_from(active)
    for (g,x),(h,y) in combinations(active,2):
        if g!=h and not compat(g,x,h,y):graph.add_edge((g,x),(h,y))
    # Restrict to point stars and pairs of intersecting threshold layers
    # to avoid exponentially many redundant mixed-threshold cliques.
    cuts=set()
    for vs in [[v for v in active if v[0]&p] for p in pts(E)]+[
              [v for v in active if v[1] in (j,k)] for j,k in combinations(range(2,t+1),2)]:
        for i,cl in enumerate(nx.find_cliques(graph.subgraph(vs))):
            if i>=10000:break
            if len(cl)<2:continue
            cuts.add(tuple(sorted((orb(g)[0],j) for g,j in cl)))
    # An orbit-averaged clique inequality: variable columns have total
    # mass equal to orbit size, hence scale by group order / orbit size.
    co={g:n for g,n in groups(G)}
    for i,cl in enumerate(sorted(cuts)):
        r=row(("cut",i),-len(stab))
        for (g,j),n in Counter(cl).items():
            gates[g].append((j,(r,n*(len(stab)//co[g]))))
    def gs(g,b):
        for j,r in gates[g]:
            if b>=j:
                if isinstance(r,tuple):yield r[0],-r[1]
                else:yield r,-1
    for l,n in groups(L):
        a=len(obj);m=len(inc[l])-1
        for b in range(lo[l],hi[l]+1):
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),
                (supp,int(b>0 and sub(l,X))),*gs(l,b)]
            st.extend((w(u,l),-b) for u in (0,)+pts(l))
            st.extend((match(l,h,b),-1) for h in inc[l])
            col((-11-m*b)*comb(b,2)+m*comb(b,3),st)
        finish(a,n)
    for h,n in groups(H):
        a=len(obj);es=ed[h]
        stars=[[j for j,l in enumerate(es) if l&p] for p in pts(h)]
        dis=[(j,k) for j,k in combinations(range(len(es)),2) if not es[j]&es[k]]
        perms={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in v)<bs for v in perms):continue
            low=max([lo[h]]+[sum(bs[j] for j in ix) for ix in stars]+[bs[j]+bs[k] for j,k in dis])
            con=[(match(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(low,hi[h]+1):
                st=con+[(w(u,h),-c) for u in (0,)+pts(h)]+[(r,-c) for r in dr]
                st.extend([(vol,-c**3+3*c*sum(b*b for b in bs)),(tall,int(t==c)),
                           (supp,int(c>0 and sub(h,X))),*gs(h,c)])
                col(-comb(c,3)+c*sum(comb(b,2) for b in bs),st)
        finish(a,n)
    for u,n in groups((0,)+pts(E)):
        a=len(obj)
        for q in pts(E^u):col(0,[(w(u,g),1) for g in G if sub(u,g) and g&q])
        finish(a,12*n)
    R=len(rhs);N=len(obj)
    for j,(a,b,n) in enumerate(blocks):
        rr.extend([R+j]*(b-a));cc.extend(range(a,b));dd.extend([1]*(b-a))
    M=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqs);ge=np.flatnonzero(~np.array(eqs));er=np.r_[eq,np.arange(R,M.shape[0])]
    rhs=np.array(rhs+[n for a,b,n in blocks],dtype=np.int64);obj=np.array(obj,dtype=np.int64)
    sol=linprog(obj,A_ub=-M[ge],b_ub=-rhs[ge],A_eq=M[er],b_eq=rhs[er],bounds=(0,None),
                method="highs",options={"threads":1,"time_limit":5})
    if not sol.success:
        na,ne=len(ge),len(eq)
        M1=hstack([-M[ge],-eye(na),coo_matrix((na,2*ne))],format='csr')
        Id=vstack([eye(ne),coo_matrix((len(blocks),ne))],format="csr")
        M2=hstack([M[er],coo_matrix((len(er),na)),Id,-Id],format="csr")
        sol=linprog(np.r_[obj,np.full(na+2*ne,500)],A_ub=M1,b_ub=-rhs[ge],A_eq=M2,b_eq=rhs[er],
                    bounds=(0,None),method="highs",options={"threads":1,"time_limit":5})
    if not sol.success:return None,configs,len(cuts)
    den=10**6;y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:len(eq)]).astype(np.int64)
    assert max(abs(int(i)) for i in y)*int(np.asarray(abs(M[:R]).sum(axis=0)).max())<2**60
    net=den*obj-M[:R].T@y
    total=165*den+sum(int(z)*int(k) for z,k in zip(y,rhs))
    total+=sum(n*int(net[a:b].min()) for a,b,n in blocks)
    return -((-total)//den),configs,len(cuts)

for b in (6,5):
    for A in sorted({min(f[l] for f in autos) for l in L}):
        if time.monotonic()-start>258:break
        v,configs,n=run(A,b)
        print("sole heavy",A,b,"integer P >=",v,"mixed clique rows",n,
              "threshold, maximal sets, quotient states, max cardinality",configs,flush=True)
tmp.cleanup()
```

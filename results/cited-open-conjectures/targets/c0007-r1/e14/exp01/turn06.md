```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

start = monotonic()
A = range(4)
pairs = list(C(A,2))
P = []
for s in (26,27,28):
    for r in range(5,s-20):
        zs = [z for z in CW([u for u in range(1,16) if u.bit_count()>=2],r)
              if sum(u.bit_count()-1 for u in z)==s-21]
        for m in CW(range(5),4):
            if sum(m)!=21-r:
                continue
            perm = [[sum(1<<p[i] for i in A if u>>i&1) for u in range(16)]
                    for p in permutations(A) if tuple(m[i] for i in p)==m]
            for z in zs:
                d = tuple(m[i]+sum(u>>i&1 for u in z) for i in A)
                if min(d)>=6 and all(2+m[i]+m[j]+z.count(1<<i|1<<j)<=12 for i,j in pairs):
                    if all(tuple(sorted(f[u] for u in z))>=z for f in perm):
                        P.append((s,m,z,d))
keys = sorted({(m[i],m[j],z.count(1<<i|1<<j)) for s,m,z,d in P for i,j in pairs})

# Enumerate every ordered red-triangle-free/AP6-free graph by adjoining the
# last vertex. Its red neighbourhood must be a blue clique. Project onto the
# four counts LR, LU, RU, UU for *every* possible marked red pair of roots.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
int B[12]{},wanted[6][6][6]{},pc[4096]{},below[4096]{};
long long counts[13]{},minedge[13];
set<U> result[6][6][6];
int lo(int s){return s&-s;}
int ix(int s){return __builtin_ctz((unsigned)s);}
int between(int a,int b){
    int n=0;
    for(;a;a^=lo(a))n+=pc[B[ix(a)]&b];
    return n;
}
void record(int n,int e){
    int all=(1<<n)-1;
    counts[n]++;minedge[n]=min(minedge[n],(long long)e);
    for(int i=0;i<n;i++)for(int x=all&~B[i]&~((1<<(i+1))-1);x;x^=lo(x)){
        int j=ix(x),u=B[i]&B[j],l=B[i]^u,r=B[j]^u;
        assert(pc[l]+pc[r]+pc[u]==n-2);
        int a=pc[l],b=pc[r],q=pc[u];
        if(a>b){swap(a,b);swap(l,r);}
        if(a>4||b>4||q>4||!wanted[a][b][q])continue;
        int lr=between(l,r),lu=between(l,u),ru=between(r,u);
        int uu=e-(a*(a+1)+b*(b+1))/2-2*q-lr-lu-ru;
        assert(uu>=0 && uu<=q*(q-1)/2);
        auto &S=result[a][b][q];
        S.insert(lr|(lu<<5)|(ru<<10)|(uu<<15));
        if(a==b)S.insert(lr|(ru<<5)|(lu<<10)|(uu<<15));
    }
}
void dfs(int,int,int,int);
void extend(int n,int e,int D,int H,int red,int remain){
    int all=(1<<n)-1,s=all^red;
    if(!((s&(s-1))&H)){
        int h=H|(s&below[s&D]);
        B[n]=s;
        for(int p=s;p;p^=lo(p))B[ix(p)]|=1<<n;
        dfs(n+1,e+pc[s],D|s,h);
        for(int p=s;p;p^=lo(p))B[ix(p)]^=1<<n;
        B[n]=0;
    }
    while(remain){
        int v=lo(remain);remain^=v;
        extend(n,e,D,H,red|v,remain&B[ix(v)]);
    }
}
void dfs(int n,int e,int D,int H){
    record(n,e);
    if(n<12)extend(n,e,D,H,0,(1<<n)-1);
}
int main(){
    int a,b,q;while(cin>>a>>b>>q)wanted[a][b][q]=1;
    fill(minedge,minedge+13,1000000);
    for(int s=1;s<4096;s++){pc[s]=pc[s^lo(s)]+1;below[s]=(1<<(31-__builtin_clz(s)))-1;}
    dfs(0,0,0,0);
    for(int n=0;n<=12;n++)cout<<"N "<<n<<" "<<counts[n]<<" "<<minedge[n]<<"\n";
    for(a=0;a<=4;a++)for(b=a;b<=4;b++)for(q=0;q<=4;q++)
        for(U x:result[a][b][q])cout<<"S "<<a<<" "<<b<<" "<<q<<" "
            <<(x&31)<<" "<<((x>>5)&31)<<" "<<((x>>10)&31)<<" "<<(x>>15)<<"\n";
}
'''
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"sectors")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    data = subprocess.run([exe],input="".join("%d %d %d\n"%k for k in keys),
                          text=True,capture_output=True,check=True,timeout=155).stdout
shapes = defaultdict(list)
emin2 = {}
orders = {}
for line in data.splitlines():
    tag,*z = line.split()
    z = tuple(map(int,z))
    if tag=="N":
        n,k,e=z
        orders[n]=k
        emin2[n]=e
    else:
        shapes[z[:3]].append(z[3:])
assert (orders[10],orders[11],orders[12])==(3606865,288512,301)
print("exact triangle-free ordered graph counts and blue minima:",[(n,orders[n],emin2[n]) for n in range(6,13)],
      "elapsed",round(monotonic()-start,1),flush=True)

# Obtain short integer supporting directions. Floating hulls merely suggest
# directions; EVERY support value is recomputed exactly on the complete list.
supports={}
for key in keys:
    Z=np.array(shapes[key],dtype=np.int64)
    dirs=set()
    for c in product((-1,0,1),repeat=4):
        if any(c):
            dirs.add(c)
    cols=np.flatnonzero(np.ptp(Z,axis=0))
    if len(cols)>=2 and np.linalg.matrix_rank((Z-Z[0])[:,cols])==len(cols):
        hull=ConvexHull(Z[:,cols])
        for eq in hull.equations:
            v=eq[:-1]/max(abs(eq[:-1]))
            for k in range(1,65):
                y=np.rint(v*k).astype(int)
                if max(abs(y-v*k))<1e-6:
                    h=[0]*4
                    for i,x in zip(cols,y):
                        h[i]=int(x)
                    dirs.add(tuple(h))
                    break
    # Ignore directions already implied by the four coordinate boxes.
    mn=Z.min(axis=0).tolist(); mx=Z.max(axis=0).tolist()
    supports[key]=[]
    for w in sorted(dirs):
        rhs=int(np.max(Z@w))
        if sum(x!=0 for x in w)==1 or rhs<sum(c*(mx[i] if c>0 else mn[i]) for i,c in enumerate(w)):
            supports[key].append((w,rhs))
print("rooted sector key / realizable count vectors / certified supporting inequalities",
      [(key,len(shapes[key]),len(supports[key])) for key in keys],flush=True)

# Lower bound for K4-free ordered red graphs. In an n-vertex graph of minimum
# blue degree d, the red neighbours of a degree-d vertex give a triangle-free
# graph. Its blue neighbours contain no blue K5. The latter fact gives the
# Turan upper bound on edges subtracted in the degree-sum identity.
def turan4(n):
    return comb(n,2)-sum(comb((n+t)//4,2) for t in range(4))
emin3={0:0}
for n in range(1,19):
    vals=[]
    for d in range(max(0,n-13),n):
        T=n-1-d
        vals.append(max((n*d+1)//2, d+emin3[n-1],
                        d+emin2[T]+emin3[d],d*d-turan4(d)+emin2[T]))
    emin3[n]=max(min(vals),sum(comb((n+t)//3,2) for t in range(3)))
emin3[18]=max(58,emin3[18])  # previously established neighbourhood bound
print("K4-free ordered blue lower bounds, sizes 12..18",[emin3[n] for n in range(12,19)],flush=True)

# Integer-linear necessary conditions on aggregated support-class edge counts.
# A rejected LP is counted ONLY if an exact nonnegative integer combination
# of its inequalities contradicts the integer variable boxes.
def audit(profile,e):
    s,m,z,d=profile
    sup=tuple(1<<i for i in A)+tuple(sorted(set(z)))
    M=tuple(m)+tuple(z.count(h) for h in sup[4:])
    ng=len(M)
    base=tuple(d)+tuple(6 for _ in sup[4:])
    G=range(ng)
    edges=[(i,j) for i in G for j in range(i,ng) if i!=j or (i>=4 and M[i]>=2)]
    dim=len(edges)
    cap=[M[i]*M[j] if i!=j else comb(M[i],2) for i,j in edges]
    index={p:k for k,p in enumerate(edges)}
    eye=np.eye(dim,dtype=np.int64)
    zero=np.zeros(dim,dtype=np.int64)
    def x(i,j):
        k=index.get(tuple(sorted((i,j))))
        return zero if k is None else eye[k]
    # All named affine expressions are (optional coefficients, fixed count).
    def induced(groups):
        I=set(groups)
        return sum((x(i,j) for i,j in edges if i in I and j in I),zero.copy()),sum(comb(M[i],2) for i in I if i<4)
    def deg(i):
        fixed=M[i]*sup[i].bit_count()+(M[i]*(M[i]-1) if i<4 else 0)
        return sum((x(i,j) for j in G),zero.copy())+x(i,i),fixed
    DE=[deg(i) for i in G]
    cons={}
    def le(a,b):
        aa=tuple(map(int,a))
        cons[aa]=min(int(b),cons.get(aa,10**9))
    fixed=s+sum(comb(t,2) for t in m)
    le(np.ones(dim,dtype=int),e-fixed)
    le(-np.ones(dim,dtype=int),fixed-e)
    # Include explicit boxes for independently checkable Farkas combinations.
    for k in range(dim):
        le(eye[k],cap[k]);le(-eye[k],0)
    for i in G:
        a,b=DE[i];le(-a,b-M[i]*base[i])
    for h in A:
        I=[i for i in G if not (sup[i]>>h&1)]
        J=[i for i in G if sup[i]>>h&1]
        roots=[i for i in A if i!=h]
        n=24-d[h]
        a,b=induced(I)
        b+=sum(M[i]*sum(sup[i]>>r&1 for r in roots) for i in I)
        le(-a,b-emin3[n]);le(a,4*n-10-b)
        for i in I:
            v=sum((x(i,j) for j in I),zero.copy())+x(i,i)
            f=M[i]*sum(sup[i]>>r&1 for r in roots)+(M[i]*(M[i]-1) if i<4 else 0)
            le(-v,f-M[i]*(n-13))
        # A lower bound on incidence in N, equivalently e(N) >= sum d(N)-e+e(T).
        a,b=induced(J)
        le(-a,e-emin3[n]+b-sum(M[i]*base[i] for i in J))
        le(a,turan4(d[h])-b)
    for i,j in pairs:
        u=(1<<i)|(1<<j)
        k=sup.index(u) if u in sup else None
        q=z.count(u)
        xx=(x(i,j),x(i,k) if q else zero,x(j,k) if q else zero,x(k,k) if q else zero)
        for w,rhs in supports[m[i],m[j],q]:
            le(sum((p*v for p,v in zip(w,xx) if p),zero.copy()),rhs)
        groups=[i,j]+([k] if q else [])
        for p in groups:
            for t in groups:
                if p>=t:
                    continue
                need=d[i]+d[j]-base[p]-base[t]
                if need>0:
                    # Each red pair outside the two complementary anchors
                    # requires total global degree at least d_i+d_j.
                    l=-need*x(p,t)-M[t]*DE[p][0]-M[p]*DE[t][0]
                    rhs=(M[t]*(DE[p][1]-base[p]*M[p])+M[p]*(DE[t][1]-base[t]*M[t])
                         -need*M[p]*M[t])
                    le(l,rhs)
    aa=np.array(list(cons),dtype=np.int64)
    bb=np.array(list(cons.values()),dtype=np.int64)
    # Minimize a common violation. The sign of a floating optimum is NEVER
    # used as a certificate of impossibility.
    res=linprog([0]*dim+[1],A_ub=np.column_stack((aa,-np.ones(len(aa)))),b_ub=bb,
                bounds=[(None,None)]*dim+[(0,None)],method="highs")
    if not res.success or res.fun<=1e-7:
        return None
    y=-res.ineqlin.marginals
    for scale in (1,2,3,4,6,12,24,60,120,840,10080,1000000,100000000):
        yy=[max(0,round(float(z)*scale)) for z in y]
        nz=[(n,i) for i,n in enumerate(yy) if n]
        left=[sum(n*int(aa[i,j]) for n,i in nz) for j in range(dim)]
        right=sum(n*int(bb[i]) for n,i in nz)
        lower=sum(min(0,k)*bound for k,bound in zip(left,cap))
        if lower>right:
            return len(nz),lower-right
    return None

result=defaultdict(Counter)
small=[]
for p in P:
    s,m,z,d=p
    for e in (89,90):
        cert=audit(p,e)
        result[s,e]["exact_exclusion" if cert else "not_excluded"]+=1
        if cert and len(small)<12:
            small.append((s,e,m,z,cert))
print("support-count relaxation outcomes",dict(result),
      "first certificates (profile, nonzero multipliers, verified integer gap)",small,
      "elapsed",round(monotonic()-start,2))
```

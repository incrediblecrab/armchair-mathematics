```python
import subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import combinations as ch, combinations_with_replacement as cwr, permutations
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
codes=['00000/00001/10000','00000/00010/01000','00000/00100/00100',
       '00001/00001/01000','00001/00010/00100','00010/00010/00010',
       '00010/00010/10100','00010/00100/10010','00010/01000/10001',
       '00100/00100/01010','00100/00100/10001','00010/00101/01010',
       '00010/01001/01001','00100/00101/01001','00100/01010/10101',
       '00101/00101/00101','00200/01010/01010','01002/01010/01010']
B=set()
for code in codes:
    a=code.split('/')
    for v in (a,[s[::-1] for s in a]):
        for p in permutations(v): B.add(tuple(map(int,''.join(p))))
B=sorted(B); assert len(B)==112
@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    cells=[(i,j) for i in range(n) for j in range(nu[i]-1,la[i]-1,-1)]
    u=[0]*n; tab={}
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; s=0
        for a in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),n-1))+1):
            if u[a]==mu[a] or (a and u[a]==u[a-1]): continue
            u[a]+=1; tab[i,j]=a; s+=rec(k+1); del tab[i,j]; u[a]-=1
        return s
    return rec(0)
H=[tuple(int(i==j) for j in range(15)) for i in range(15)]
for r in range(1,6):
    ss=list(ch(range(6),r))
    ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
                    H.append(tuple(6*sum(i<h for i in q)-r*h
                                   for q in (a,b,tuple(5-i for i in c)) for h in range(1,6)))
assert len(H)==536
heights=np.asarray(H,dtype=np.int64)@np.array(B,dtype=np.int64).T
assert heights.min()==0
def bits(v): return sum(1<<int(i) for i in np.flatnonzero(v))
Z=[bits(r==0) for r in heights]
support=[bits(r) for r in B]
masks=[s for k in range(1,6) for s in ch(range(1,6),k)]
todo=[]
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual: continue
    ids=tuple(5*j+h-1 for j,s in enumerate(T) for h in s)
    g=sum(1<<i for i in ids)
    atoms=tuple(i for i,s in enumerate(support) if s&g==s)
    am=sum(1<<i for i in atoms)
    if not am or any((Z[i]&am)==am for i in (*ids,*range(15,len(H)))): continue
    # In the absence of a rectifiable Horn equality the nominal dimension
    # can underestimate the actual dimension; classify using the cone span below.
    e=[(0,)+s+(6,) for s in T]
    nominal=10-sum((b-a)*(b-a-1)//2 for a in e for a,b in zip(a,a[1:]))
    todo.append((T,ids,atoms,am,1+(T!=dual),nominal))

# All normalized hive generators need not be recomputed to find the universal
# equalities: solve for the rational affine hull of each wall-restricted hive cone.
import ctypes as C, ctypes.util as U
P,I=C.c_void_p,C.c_int
lib=C.CDLL(U.find_library("isl"))
def bind(n,r,*a):
    f=getattr(lib,"isl_"+n); f.restype=r; f.argtypes=list(a); return f
ctx=bind("ctx_alloc",P)()
br=bind("basic_set_read_from_str",P,P,C.c_char_p); detect=bind("basic_set_detect_equalities",P,P)
em=bind("basic_set_equalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); ve=bind("mat_get_element_val",P,P,I,I)
vn=bind("val_get_num_si",C.c_long,P); vf=bind("val_free",P,P)
mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
eye=np.eye(25,dtype=int); zero=np.zeros(25,dtype=int)
L=list(eye[:5]); inds=[(i,j) for i in range(6) for j in range(i+1) if (i,j)!=(5,5)]
index={ij:k for k,ij in enumerate(inds,5)}
def v(i,j): return eye[index[i,j]] if (i,j) in index else zero
def sm(a): return sum(a,zero)
la=[sm(L[i:]) for i in range(6)]
mu=[sm(v(i,j) for i in range(6)) for j in range(6)]
nu=[la[i]+sm(v(i,j) for j in range(6)) for i in range(6)]
G=L+[mu[i]-mu[i+1] for i in range(5)]+[nu[i]-nu[i+1] for i in reversed(range(5))]
Q=list(eye)
for i in range(1,6):
    for j in range(i+1): Q.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
    for j in range(1,i+1): Q.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))
def ex(r): return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
base=['{ rat: ['+','.join('x%d'%i for i in range(25))+'] : '+ ' and '.join(ex(r)+'>=0' for r in Q)]
walls=[ex(r)+'=0' for r in G]
# On these strict-Horn strata the boundary span has dimension len(ids).
classified=[]
for T,ids,atoms,am,m,nom in todo:
    b=detect(br(ctx,(' and '.join(base+[s for i,s in enumerate(walls) if i not in ids])+' }').encode()))
    assert b
    mat=em(b,0,1,2,3,4); assert mat
    d=25-nr(mat)-len(ids); mf(mat); bf(b)
    if d>=5: classified.append((d,T,ids,atoms,am,m))
assert sum(o[-1] for o in classified)==240+142+70+21+5+1

# For a subset P of facets, maintain the minimal points with positive
# height on P. To impose positivity on f, a generator g at zero height
# is replaced by g+b for atoms b with f(b)>0. Remove a candidate iff
# subtracting a single atom still satisfies all the imposed inequalities.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using K=array<unsigned char,15>;
struct Hash {
    size_t operator()(const K& x)const {
        uint64_t h=1469598103934665603ULL;
        for(auto a:x) h=(h^a)*1099511628211ULL;
        return h;
    }
};
using Mask=unsigned __int128;
struct Gen { K x; vector<short> h; };
struct Row { vector<Mask> allowed; int maxv,used=0; };
using U=uint64_t;
struct Count {
    int l[6]{},m[6]{},v[6]{},a[7][6]{},u[6]{};
    U rec(int i,int j,int left,int upper,int width){
        if(i==6) return 1;
        if(j>i){
            if(left) return 0;
            for(int t=0;t<=i;t++) u[t]+=a[i][t];
            int w=i==5?0:v[i+1]-l[i+1];
            U s=rec(i+1,0,w,i==5?0:l[i]-l[i+1],w);
            for(int t=0;t<=i;t++) u[t]-=a[i][t];
            return s;
        }
        int hi=min({left,m[j]-u[j],upper-(width-left)});
        if(j) hi=min(hi,u[j-1]-u[j]);
        int lo=(j==i)?left:0; if(i==5) lo=max(lo,m[j]-u[j]);
        U ans=0;
        for(int t=lo;t<=hi;t++){
            a[i][j]=t;
            U z=rec(i,j+1,left-t,upper+(i?a[i-1][j]:0),width);
            assert(UINT64_MAX-ans>=z); ans+=z;
        }
        a[i][j]=0; return ans;
    }
    U run(K x){
        int c[6]{},s=0;
        for(int i=4;i>=0;i--){
            l[i]=l[i+1]+x[i]; m[i]=m[i+1]+x[5+i]; c[i]=c[i+1]+x[10+i];
            s+=l[i]+m[i]+c[i];
        }
        assert(s%6==0);
        for(int i=0;i<6;i++){ v[i]=s/6-c[5-i]; assert(v[i]>=l[i]); }
        int w=v[0]-l[0]; return rec(0,0,w,w,w);
    }
};
int main(){
    int n,m; cin>>n>>m; assert(0<n && n<=112 && m>0);
    vector<Gen> b(n); vector<Row> r(m);
    for(auto& u:b){ for(auto& a:u.x){int v;cin>>v;a=v;} u.h.resize(m); }
    for(int j=0;j<m;j++){
        int mx=0;
        for(auto& u:b){ int a;cin>>a;assert(a>=0&&a<500);u.h[j]=a;mx=max(mx,a); }
        r[j].maxv=mx; r[j].allowed.assign(mx+1,0);
        for(int i=0;i<n;i++) for(int h=b[i].h[j];h<=mx;h++) r[j].allowed[h]|=Mask(1)<<i;
    }
    vector<Gen> g(1); g[0].x={};g[0].h.assign(m,0);
    while(true){
        int f=-1; long long best=LLONG_MAX;
        for(int j=0;j<m;j++) if(!r[j].used){
            long long z=0,p=0;
            for(auto& u:g) z+=u.h[j]==0;
            for(auto& u:b) p+=u.h[j]>0;
            if(z*p<best){best=z*p;f=j;}
        }
        if(f<0) break;
        r[f].used=1; vector<Gen> out;
        unordered_set<K,Hash> seen;
        for(auto& u:g){
            if(u.h[f]){out.push_back(std::move(u));continue;}
            for(auto& v:b) if(v.h[f]){
                K x; for(int a=0;a<15;a++){int w=u.x[a]+v.x[a];assert(w<255);x[a]=w;}
                if(!seen.insert(x).second)continue;
                Mask possible=r[f].allowed[v.h[f]-1];
                for(int j=0;possible && j<m;j++){
                    int h=u.h[j]+v.h[j]-r[j].used; assert(h>=0);
                    if(h<r[j].maxv) possible&=r[j].allowed[h];
                }
                if(possible)continue;
                Gen w;w.x=x;w.h.resize(m);
                for(int j=0;j<m;j++){int t=u.h[j]+v.h[j];assert(t<32767);w.h[j]=t;}
                out.push_back(std::move(w));
            }
        }
        g.swap(out);assert(!g.empty());
    }
    map<U,int> hist;K witness{};U lo=UINT64_MAX;
    for(auto& u:g){
        U z=Count().run(u.x);assert(z>0);hist[z]++;
        if(z<lo){lo=z;witness=u.x;}
    }
    for(auto [f,c]:hist)cout<<f<<' '<<c<<' ';
    cout<<"\n";for(int a:witness)cout<<a<<' ';cout<<"\n";
}
'''.replace('#include <array>','#include <array>\n#include <climits>')
def data(item):
    d,T,ids,atoms,am,m=item
    allz={}
    for i in (*ids,*range(15,len(H))): allz[Z[i]&am]=i
    maxz=[]
    for z in sorted(allz,key=int.bit_count,reverse=True):
        if not any(z&a==z for a in maxz): maxz.append(z)
    rows=[]
    for z in sorted(maxz,key=lambda z:(allz[z]>=15,allz[z])):
        r=tuple(int(a) for a in heights[allz[z],list(atoms)])
        g=reduce(gcd,r,0); assert g
        rows.append(tuple(a//g for a in r))
    return '\n'.join(' '.join(map(str,row)) for row in
                     [(len(atoms),len(rows))]+[B[i] for i in atoms]+rows)+'\n'
def rebuild(x):
    a,b,c=[tuple(sum(x[5*j+i:5*j+5]) for i in range(6)) for j in range(3)]
    t,r=divmod(sum(a+b+c),6); assert not r
    return a,b,tuple(t-z for z in reversed(c))

with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/"ideal.cpp"; exe=Path(tmp)/"ideal"; src.write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++"); assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    stats=Counter(); gens=Counter(); pending=[]; witness={}
    # Include the full cone first to measure the cost of the hardest face.
    classified.sort(key=lambda v:(-int(v[0]==10),v[0],len(v[2]),v[1]))
    for idx,item in enumerate(classified):
        d,T,ids,atoms,am,m=item
        if time.monotonic()-start>267:
            print("budget reached at",idx,"of",len(classified),flush=True); break
        t=time.monotonic()
        try:
            run=subprocess.run([str(exe)],input=data(item),text=True,capture_output=True,check=True,
                               timeout=min(20,max(1,273-(t-start))))
        except subprocess.TimeoutExpired:
            pending.append((idx,d,T)); continue
        row,w=run.stdout.splitlines(); nums=list(map(int,row.split()))
        hist=dict(zip(nums[::2],nums[1::2])); f=min(hist)
        x=tuple(map(int,w.split())); abc=rebuild(x)
        assert LR(*abc)==f,(T,f,abc)
        stats[d,f]+=m
        for z,num in hist.items(): gens[d,z]+=m*num
        if d not in witness or f<witness[d][0]:
            witness[d]=(f,T,abc)
            print("minimum",d,witness[d],"generators",sum(hist.values()),
                  "largest coefficient",max(hist),"seconds",round(time.monotonic()-t,2),flush=True)
        if f<=3: print("CANDIDATE",d,T,abc,flush=True)
        if (idx+1)%50==0: print("processed",idx+1,"seconds",round(time.monotonic()-start,1),flush=True)
    print("unfinished within prefix",pending)
    print("completed face minima",sorted(stats.items()))
    print("generator totals by dimension",{d:sum(v for (dd,f),v in gens.items() if dd==d) for d in witness})
    print("attained minima",witness)
```

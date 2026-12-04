```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from math import lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import subprocess

# Replay the complete three-multiplier fan. Find four actual integer hives,
# using bounded edge gradients rather than adding one tableau box at a time.
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:i for i,p in enumerate(V)}
edges={}
eq=[]
def equality(pos,neg):
    assert not set(pos)&set(neg)
    eq.append([i+1 for i in pos]+[-i-1 for i in neg])
directions=[(1,0),(0,1),(-1,1)]
for di,(a,b) in enumerate(directions):
    for p in V:
        q=(p[0]+a,p[1]+b)
        if q in vi:
            e=45+len(edges); edges[p,q]=e
            equality([vi[q]],[vi[p],e])
def oriented(p,q):
    return (edges[p,q],1) if (p,q) in edges else (edges[q,p],-1)
def eq_signed(terms):
    equality([i for i,s in terms if s==1],[i for i,s in terms if s==-1])
for a,b in directions:
    for p in V:
        if (p[0]-a,p[1]-b) in vi: continue
        line=[p]
        while (q:=(line[-1][0]+a,line[-1][1]+b)) in vi: line.append(q)
        if len(line)>2:
            equality([edges[x,y] for x,y in zip(line,line[1:])]+[vi[line[0]]],[vi[line[-1]]])
for p,q in edges:
    for dx,dy in directions:
        r=(p[0]+dx,p[1]+dy)
        if r==q or r not in vi or not ((q,r) in edges or (r,q) in edges): continue
        if vi[q]<vi[r]:
            u,s=oriented(q,r)
            eq_signed([(edges[p,q],1),(u,s),(edges[p,r],-1)])
D=[]; rh0=45+len(edges)
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for p in V:
        i,j=p;q=(i+a,j+b);r=(i+c,j+d);s=(i+a+c,j+b+d)
        if not all(x in vi for x in (q,r,s)): continue
        rid=rh0+len(D)
        row=np.zeros(45,dtype=np.int32); row[[vi[p],vi[q],vi[r],vi[s]]]=[-1,1,1,-1]
        D.append(row)
        for t,u in ((q,r),(r,q)):
            k,h=oriented(p,t); l,z=oriented(u,s)
            eq_signed([(k,h),(l,-z),(rid,-1)])
D=np.array(D)
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]
edgeform=np.zeros((3,8,45),dtype=np.int32)
for f,side in enumerate(sides):
    for j in range(8):
        edgeform[f,j,vi[side[j+1]]]=1; edgeform[f,j,vi[side[j]]]=-1
pairs=defaultdict(list)
for i,j in combinations(range(84),2):
    pairs[(D[i]+D[j]).tobytes()].append((i,j))
for f,side in enumerate(sides):
    for j in range(7):
        a,b,c=side[j:j+3]
        for i,k in pairs[(edgeform[f,j]-edgeform[f,j+1]).tobytes()]:
            equality([edges[a,b]],[edges[b,c],rh0+i,rh0+k])
for g in pairs.values():
    for (a,b),(c,d) in combinations(g,2): equality([rh0+a,rh0+b],[rh0+c,rh0+d])
assert D.shape==(84,45) and rh0==153

def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]; right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells);used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1;w[k]=z;ans+=dfs(k+1,lim-ans);used[z]-=1
            if ans==lim:break
        return ans
    return dfs(0,2)

horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p);items.append(item);by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    horn.append((i,j,k,r))
                    if i!=j:horn.append((j,i,k,r))
horn.sort()
assert len(set(horn))==len(horn)==8499
subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
F=subs@edgeform
pool=[]
for i,j,k,r in horn:
    h=F[0,i]+F[1,j]-F[2,k]
    z=linprog(np.zeros(84),A_eq=D.T,b_eq=h,bounds=(0,None),method="highs")
    assert z.success
    ids=np.flatnonzero(z.x>1e-8)
    coeff=np.rint(z.x[ids]).astype(np.int32)
    assert min(coeff)>0 and np.array_equal(coeff@D[ids],h)
    pool.append(list(zip(map(int,ids),map(int,coeff))))
rev=lambda m,n:int(f"{m:0{n}b}"[::-1],2)
H=np.array([(i,j,rev(k,8),r) for i,j,k,r in horn],dtype=np.int16).T
P=np.array([[(m>>j).bit_count() for j in range(8)] for m in range(128)],dtype=np.int16)
W=P.sum(axis=1);SS=P@subs.T
forms=np.array([8*SS[:,H[f]]-W[:,None]*H[3] for f in range(3)],dtype=np.int16)
def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128)))
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(rev(m,7) for m in t))]
print("Hive interval constraints",len(eq),"exact Horn identities",len(pool),"supports",len(reps),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z=long long;using V=array<Z,3>;
V add(V a,V b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}
V mul(Z k,V a){for(auto&v:a)v*=k;return a;}
V dv(V a,Z k){for(auto&v:a){assert(v%k==0);v/=k;}return a;}
Z dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
Z gc(V a){return gcd(a[0],gcd(a[1],a[2]));}
V prim(V a){return dv(a,gc(a));}
Z mod(Z a,Z m){return (a%m+m)%m;}
Z eg(Z a,Z b,Z& x,Z& y){
    if(!b){x=a<0?-1:1;y=0;return abs(a);}
    Z p,q,d=eg(b,a%b,p,q);x=q;y=p-(a/b)*q;return d;
}
V bez(V a){Z p,q,r,s,g=eg(a[0],a[1],p,q);assert(eg(g,a[2],r,s)==1);return {p*r,q*r,s};}
struct Lat{
    V w,b{};int j=0,m;
    Lat(V W):w(W){Z g=gcd(8LL,gc(w));m=8/g;w=dv(w,g);if(m==1)return;
        while(w[j]%2==0)j++;for(int i=0;i<3;i++)if(i!=j)b[i]=mod(-w[j]*w[i],m);}
    V coord(V v){Z z=v[j]-dot(b,v);assert(z%m==0);v[j]=z/m;return v;}
    V orig(V v){v[j]=m*v[j]+dot(b,v);return v;}
    V ray(V v){v=prim(v);return mul(m/gcd((Z)m,dot(w,v)),v);}
};
int weight[128]{},side[3][9],up[128][8];int16_t form[3][128][8499];
vector<pair<int,int>>cert[8499];
struct Row{int n=0,id[12],sg[12];};
vector<Row>rows;vector<int> adj[237];
struct State{int lo[237],hi[237];};
struct Work{
    int buf[1024],s=0,n=0;bool on[1024]{};
    void put(int k){if(!on[k]){on[k]=true;buf[(s+n++)%1024]=k;assert(n<=1024);}}
    int pop(){int k=buf[s++%1024];n--;on[k]=false;return k;}
};
bool prop(State &v,int seed){
    Work q;
    if(seed<0){for(int i=0;i<(int)rows.size();i++)q.put(i);}
    else for(int i:adj[seed])q.put(i);
    while(q.n){
        auto &r=rows[q.pop()];int ll=0,hh=0;
        for(int p=0;p<r.n;p++){int i=r.id[p];
            if(r.sg[p]>0){ll+=v.lo[i];hh+=v.hi[i];}else{ll-=v.hi[i];hh-=v.lo[i];}}
        if(ll>0||hh<0)return false;
        for(int p=0;p<r.n;p++){
            int i=r.id[p],l=v.lo[i],h=v.hi[i],nl,nh;
            if(r.sg[p]>0){nl=max(l,h-hh);nh=min(h,l-ll);}
            else{nl=max(l,h+ll);nh=min(h,l+hh);}
            if(nl!=l||nh!=h){if(nl>nh)return false;v.lo[i]=nl;v.hi[i]=nh;for(int z:adj[i])q.put(z);}
        }
    }return true;
}
long long visits=0;uint64_t hf=14695981039346656037ULL;
int run(V t,V x,int budget,bool horn,int mode){
    int q=0;for(int f=0;f<3;f++)q+=weight[t[f]]*x[f];assert(q%8==0);q/=8;
    State h;for(int i=0;i<237;i++){h.lo[i]=i>=153?0:-1000000;h.hi[i]=1000000;}
    for(int f:{0,1,2}){int cur=f==1?weight[t[0]]*x[0]:0;
        for(int j=0;j<=8;j++){
            int id=side[f][j];h.lo[id]=h.hi[id]=cur;
            if(j<8)cur+=f<2?up[t[f]][j]*x[f]:q-up[t[f]][7-j]*x[f];
        }
    }
    if(horn)for(int z=0;z<8499;z++){
        int v=form[0][t[0]][z]*x[0]+form[1][t[1]][z]*x[1]+form[2][t[2]][z]*x[2];
        assert(v>=8&&v%8==0);v/=8;
        if(v<=12)for(auto [j,c]:cert[z])h.hi[153+j]=min(h.hi[153+j],v/c);
    }
    int ans=0;set<array<int,45>> witnesses;
    auto dfs=[&](auto&&self,State&v,int seed)->void{
        if(ans==4||budget<=0)return;budget--;visits++;
        if(!prop(v,seed))return;
        int pick=-1,w=2147483647;
        for(int i=45;i<(mode?237:153);i++){
            int z=v.hi[i]-v.lo[i];if(z>0&&z<w){w=z;pick=i;}
        }
        if(pick<0){
            array<int,45> a;
            for(int i=0;i<237;i++)assert(v.lo[i]==v.hi[i]);
            for(auto &r:rows){int sum=0;for(int j=0;j<r.n;j++)sum+=r.sg[j]*v.lo[r.id[j]];assert(!sum);}
            for(int i=153;i<237;i++)assert(v.lo[i]>=0);
            copy(v.lo,v.lo+45,a.begin());assert(witnesses.insert(a).second);ans++;
            for(int h:a){hf^=uint32_t(h);hf*=1099511628211ULL;}return;
        }
        int lo=v.lo[pick],hi=v.hi[pick];
        int mid=(mode?(lo+(hi-lo)/2):lo);
        State left=v;left.hi[pick]=mid;self(self,left,pick);
        if(ans<4&&budget>0){v.lo[pick]=mid+1;self(self,v,pick);}
    };
    dfs(dfs,h,-1);return ans==4||budget>0?ans:-1;
}
int main(){
    ifstream in("forms",ios::binary);in.read((char*)form,sizeof(form));assert(in.gcount()==sizeof(form));
    for(auto &s:side)for(int &v:s)cin>>v;
    int nr;cin>>nr;assert(nr<1024);
    for(int z=0;z<nr;z++){Row r;cin>>r.n;assert(r.n<=12);
        for(int p=0;p<r.n;p++){int k;cin>>k;r.id[p]=abs(k)-1;r.sg[p]=k>0?1:-1;adj[abs(k)-1].push_back(z);}
        rows.push_back(r);}
    for(auto& cs:cert){int n;cin>>n;while(n--){int j,k;cin>>j>>k;cs.push_back({j,k});}}
    for(int m=0;m<128;m++)for(int j=0;j<8;j++)weight[m]+=(up[m][j]=__builtin_popcount(m>>j));
    int N;cin>>N;int nonempty=0;long long ng=0;map<int,int> hist;ofstream out("results");
    chrono::steady_clock::time_point t0=chrono::steady_clock::now();
    for(int ti=0;ti<N;ti++){
        V t;cin>>t[0]>>t[1]>>t[2];Lat l({weight[t[0]],weight[t[1]],weight[t[2]]});
        vector<V> verts{{1,0,0},{0,1,0},{0,0,1}},tmp;
        for(int z=0;z<8499;z++){
            V n{form[0][t[0]][z],form[1][t[1]][z],form[2][t[2]][z]};
            if(n==V{}){verts.clear();break;}if(*min_element(n.begin(),n.end())>=0)continue;
            bool neg=false;for(auto u:verts)if(dot(n,u)<0){neg=true;break;}if(!neg)continue;tmp.clear();
            for(size_t j=0;j<verts.size();j++){
                V a=verts[j],b=verts[(j+1)%verts.size()];Z p=dot(n,a),q=dot(n,b);if(p>=0)tmp.push_back(a);
                if((p<0&&q>0)||(p>0&&q<0))tmp.push_back(prim(add(mul(abs(q),a),mul(abs(p),b))));
            }verts.swap(tmp);if(verts.size()<3)break;
        }
        if(verts.size()<3)continue;
        vector<V> normals;for(int j=0;j<(int)verts.size();j++)normals.push_back(prim(cross(verts[j],verts[(j+1)%verts.size()])));
        auto strict=[&](V x){for(auto n:normals)if(dot(n,x)<=0)return false;return true;};
        V center{};for(int s=3;s<=60&&center==V{};s++)
            for(int a=1;a<s-1&&center==V{};a++)for(int b=1;b<s-a;b++){
                V x{a,b,s-a-b};if(dot(l.w,x)%l.m==0&&strict(x)){center=x;break;}
            }
        if(center==V{})center=l.ray(add(add(verts[0],verts[1]),verts[2]));
        V c=l.coord(center);assert(gc(c)==1);nonempty++;set<V>pool{center};
        for(int j=0;j<(int)verts.size();j++){
            V v=l.coord(l.ray(verts[j])),w=l.coord(l.ray(verts[(j+1)%verts.size()]));
            auto simplex=[&](V v,V w){
                V n=cross(v,w);assert(gc(n)==1);Z h=dot(n,c);assert(h>0);V s=bez(n);
                Z a=dot(s,cross(w,c)),b=dot(s,cross(c,v));
                for(Z k=1;k<h;k++)pool.insert(l.orig(dv(add(mul(k,c),add(mul(mod(k*a,h),v),mul(mod(k*b,h),w))),h)));
            };
            for(;;){Z k=gc(cross(v,w));if(k==1){simplex(v,w);break;}
                Z a=mod(-dot(bez(v),w),k);assert(a>0);V u=dv(add(w,mul(a,v)),k);simplex(v,u);v=u;}
        }
        vector<V> gs(pool.begin(),pool.end()),basis;
        sort(gs.begin(),gs.end(),[](V a,V b){Z s=dot(a,{1,1,1})-dot(b,{1,1,1});return s?s<0:a<b;});
        for(V g:gs){
            bool sub=false;for(V h:basis){bool ok=true;V r=add(g,mul(-1,h));
                for(V n:normals)if(dot(r,n)<0){ok=false;break;}if(ok){sub=true;break;}}
            if(sub)continue;basis.push_back(g);ng++;
            int val=run(t,g,90,false,0);
            if(val==-1)val=run(t,g,220,true,1);
            hist[val]++;out<<ti<<" "<<g[0]<<" "<<g[1]<<" "<<g[2]<<" "<<val<<"\n";
        }
        if(ti%128==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>217){
            cout<<"time cutoff after support index "<<ti<<endl;break;}
    }
    cout<<"nonempty "<<nonempty<<" generators "<<ng<<" search nodes "<<visits<<" histogram";
    for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;
    cout<<" exact hive stream FNV64 "<<hex<<hf<<dec<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
'''
with TemporaryDirectory(prefix="s9edge_") as name:
    wd=Path(name);(wd/"main.cpp").write_text(cpp);forms.astype("=i2").tofile(wd/"forms")
    subprocess.run(["g++","-O3","-std=c++17","main.cpp","-o","run"],cwd=wd,check=True)
    data=[" ".join(str(vi[p]) for side in sides for p in side),str(len(eq))]
    data+=[" ".join(map(str,[len(row)]+row)) for row in eq]
    data+=[" ".join(map(str,[len(cs)]+[n for p in cs for n in p])) for cs in pool]
    data+=[str(len(reps))]+["%d %d %d"%t for t in reps]
    subprocess.run(["./run"],cwd=wd,input=("\n".join(data)+"\n").encode(),check=True,timeout=240)
    raw=(wd/"results").read_bytes()
    miss=[tuple(map(int,l.split())) for l in raw.splitlines() if not l.endswith(b" 4")]
    print("basis/count SHA256",sha256(raw).hexdigest(),"unresolved",len(miss),
          "unresolved patterns",len(set(m[0] for m in miss)))
    for i,a,b,c,val in miss[:8]:
        p=P[list(reps[i])].astype(int)*np.array([a,b,c])[:,None]
        q,r=divmod(int(p.sum()),8);assert not r
        print("support",reps[i],"multipliers",(a,b,c),"lambda,mu,nu",p[0].tolist(),p[1].tolist(),
              (q-p[2,::-1]).tolist(),"count (-1=budget)",val)
```

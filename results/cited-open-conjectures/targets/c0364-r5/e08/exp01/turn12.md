```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

# Unbounded slice: on each arm all its positive gaps are equal, but the
# three positive multipliers vary independently. Compute the COMPLETE
# degree-one basis in the induced trace lattice, not just small dilates.
def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; w[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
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
                    h=int(f"{k:08b}"[::-1],2)
                    horn.append((i,j,h,r))
                    if i!=j: horn.append((j,i,h,r))
H=np.array(sorted(horn),dtype=np.int16).T
assert H.shape==(4,8499) and len(set(horn))==8499
P=np.array([[(m>>j).bit_count() for j in range(8)] for m in range(128)],dtype=np.int16)
W=P.sum(axis=1)
subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int16)
SS=P@subs.T
rows=np.array([8*SS[:,H[f]]-W[:,None]*H[3] for f in range(3)],dtype=np.int16)
def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128)));R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
assert len(reps)==7885

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z=long long;using V=array<Z,3>;using P=array<int,8>;
V add(V a,V b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}
V mul(Z k,V a){for(auto& x:a)x*=k;return a;}
V dv(V a,Z k){for(auto&x:a){assert(x%k==0);x/=k;}return a;}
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
    Lat(V W):w(W){
        Z g=gcd(8LL,gc(w));m=8/g;w=dv(w,g);
        if(m==1)return;
        while(w[j]%2==0)j++;
        for(int i=0;i<3;i++)if(i!=j)b[i]=mod(-w[j]*w[i],m);
        // Every odd residue mod 8 is its own inverse.
    }
    V coord(V v){Z z=v[j]-dot(b,v);assert(z%m==0);v[j]=z/m;return v;}
    V orig(V v){v[j]=m*v[j]+dot(b,v);return v;}
    V ray(V v){v=prim(v);return mul(m/gcd((Z)m,dot(w,v)),v);}
};
int weight[128]{};int16_t form[3][128][8499];P unitp[128]{};
int checklr(V t,V x,int cap,int budget){
    P a{},b{},v{};int best=2147483647;
    for(int dual=0;dual<2;dual++){
        array<P,3>p{};int weights[3]{},sum=0;
        for(int j=0;j<3;j++)for(int s=0;s<8;s++){
            p[j][s]=x[j]*(dual?unitp[t[j]][0]-unitp[t[j]][7-s]:unitp[t[j]][s]);
            weights[j]+=p[j][s];sum+=p[j][s];
        }
        assert(sum%8==0);
        for(int j=0;j<3;j++)if(weights[j]<best){
            best=weights[j];a=p[(j+1)%3];b=p[j];
            for(int s=0;s<8;s++)v[s]=sum/8-p[(j+2)%3][7-s];
        }
    }
    if(best>1500)return -1;
    vector<int>row,top,right,word(best);int len=0,used[8]{},start[8],last=7;
    while(last>=0&&!b[last])last--;
    for(int i=0;i<8;i++){
        if(a[i]>v[i])return 0;
        start[i]=len;
        for(int j=v[i]-1;j>=a[i];j--){
            row.push_back(min(i,last));right.push_back(j<v[i]-1?len-1:-1);
            top.push_back(i&&j>=a[i-1]&&j<v[i-1]?start[i-1]+v[i-1]-1-j:-1);len++;
        }
    }
    assert(len==best);
    auto dfs=[&](auto&&self,int k,int lim)->int{
        if(--budget<0)return -1;
        if(k==len)return 1;
        int n=0,lo=top[k]<0?0:word[top[k]]+1,hi=right[k]<0?row[k]:min(row[k],word[right[k]]);
        for(int z=lo;z<=hi;z++)if(used[z]<b[z]&&(!z||used[z]<used[z-1])){
            used[z]++;word[k]=z;int m=self(self,k+1,lim-n);used[z]--;
            if(m<0)return -1;n+=m;if(n==lim)break;
        }
        return n;
    };return dfs(dfs,0,cap);
}
int main(){
    ifstream in("forms",ios::binary);in.read((char*)form,sizeof(form));assert(in.gcount()==sizeof(form));
    for(int m=0;m<128;m++)for(int i=0;i<8;i++)weight[m]+=(unitp[m][i]=__builtin_popcount(m>>i));
    int N;cin>>N;long long sectors=0,par=0,nb=0,nonempty=0;Z maxdet=0,maxk=0,maxmult=0;
    map<int,int>hist;ofstream out("basis"),miss("miss"),cert("fan");int examples=0;
    auto t0=chrono::steady_clock::now();
    for(int ti=0;ti<N;ti++){
        V t;cin>>t[0]>>t[1]>>t[2];Lat l({weight[t[0]],weight[t[1]],weight[t[2]]});
        vector<V> verts{{1,0,0},{0,1,0},{0,0,1}},tmp;
        for(int z=0;z<8499;z++){
            V n{form[0][t[0]][z],form[1][t[1]][z],form[2][t[2]][z]};
            if(n==V{}){verts.clear();break;}
            if(*min_element(n.begin(),n.end())>=0)continue;
            bool neg=false;for(auto u:verts)if(dot(n,u)<0){neg=true;break;}
            if(!neg)continue;tmp.clear();
            for(size_t i=0;i<verts.size();i++){
                V a=verts[i],b=verts[(i+1)%verts.size()];Z p=dot(n,a),q=dot(n,b);
                if(p>=0)tmp.push_back(a);
                if((p<0&&q>0)||(p>0&&q<0))tmp.push_back(prim(add(mul(abs(q),a),mul(abs(p),b))));
            }
            verts.swap(tmp);if(verts.size()<3)break;
        }
        if(verts.size()<3)continue;
        vector<V>normals;
        for(int j=0;j<(int)verts.size();j++)normals.push_back(prim(cross(verts[j],verts[(j+1)%verts.size()])));
        V center{};auto isstrict=[&](V x){for(auto n:normals)if(dot(n,x)<=0)return false;return true;};
        for(int s=3;s<=60&&center==V{};s++)
            for(int a=1;a<s-1&&center==V{};a++)for(int b=1;b<s-a;b++){
                V x{a,b,s-a-b};if(dot(l.w,x)%l.m==0&&isstrict(x)){center=x;break;}
            }
        if(center==V{})center=l.ray(add(add(verts[0],verts[1]),verts[2]));
        assert(isstrict(center));nonempty++;
        V c=l.coord(center);assert(gc(c)==1);set<V>pool{center};
        cert<<ti<<":"<<center[0]<<","<<center[1]<<","<<center[2];
        for(auto v:verts)cert<<";"<<v[0]<<","<<v[1]<<","<<v[2];
        cert<<"\n";
        // Fan from c to each polygon edge. Split that edge into a
        // unimodular fan in its own saturated 2-dimensional lattice.
        for(int j=0;j<(int)verts.size();j++){
            V v=l.coord(l.ray(verts[j])),w=l.coord(l.ray(verts[(j+1)%verts.size()]));
            auto simplex=[&](V v,V w){
                V n=cross(v,w);assert(gc(n)==1);
                Z h=dot(n,c);assert(h>0);maxdet=max(maxdet,h);sectors++;par+=h;
                V s=bez(n);assert(dot(s,n)==1);
                Z vv=dot(s,cross(w,c)),ww=dot(s,cross(c,v));
                for(Z k=1;k<h;k++){
                    Z a=mod(k*vv,h),b=mod(k*ww,h);
                    V g=l.orig(dv(add(mul(k,c),add(mul(a,v),mul(b,w))),h));
                    assert(isstrict(g));pool.insert(g);
                }
            };
            for(;;){
                Z k=gc(cross(v,w));maxk=max(maxk,k);
                if(k==1){simplex(v,w);break;}
                V z=bez(v);Z a=mod(-dot(z,w),k);assert(a>0&&a<k);
                V u=dv(add(w,mul(a,v)),k);assert(gc(cross(v,u))==1&&gc(cross(u,w))==a);
                simplex(v,u);v=u;
            }
        }
        // Every strict lattice x in each final simplicial cone subtracts
        // a closed residual to c (if its c coefficient >=1), or to one
        // of the k=1,...,h-1 representatives (floor the other coefficients).
        vector<V> gs(pool.begin(),pool.end()),basis;
        sort(gs.begin(),gs.end(),[](V a,V b){Z s=dot(a,{1,1,1})-dot(b,{1,1,1});return s?s<0:a<b;});
        for(V g:gs){
            bool inherit=false;
            for(V a:basis){
                V r=add(g,mul(-1,a));bool ok=true;
                for(V n:normals)if(dot(r,n)<0){ok=false;break;}
                if(ok){inherit=true;break;}
            }
            if(inherit)continue;basis.push_back(g);nb++;maxmult=max(maxmult,*max_element(g.begin(),g.end()));
            int val=checklr(t,g,4,6500);hist[val]++;
            out<<ti<<" "<<g[0]<<" "<<g[1]<<" "<<g[2]<<" "<<val<<"\n";
            if(val!=4)miss<<ti<<" "<<g[0]<<" "<<g[1]<<" "<<g[2]<<" "<<val<<"\n";
            if(val>=0&&val<4&&examples++<10)cout<<"LOW "<<ti<<" "<<g[0]<<" "<<g[1]<<" "<<g[2]<<" "<<val<<endl;
        }
    }
    cout<<"orbits "<<N<<" with strict slice "<<nonempty<<" unimodular boundary sectors "<<sectors
        <<" fundamental cosets "<<par<<" maximal normal height "<<maxdet<<" maximal initial face index "<<maxk
        <<" exact slice generators "<<nb<<" maximal multiplier "<<maxmult<<" count histogram (-1=budget)";
    for(auto[k,v]:hist)cout<<" "<<k<<":"<<v;
    cout<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
'''
with TemporaryDirectory(prefix="s9fan_") as name:
    wd=Path(name); (wd/"fan.cpp").write_text(cpp); rows.astype("=i2").tofile(wd/"forms")
    subprocess.run(["g++","-O3","-std=c++17","fan.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run(["./run"],cwd=wd,check=True,timeout=265,
                   input=(str(len(reps))+"\n"+"".join("%d %d %d\n"%t for t in reps)).encode())
    raw=(wd/"basis").read_bytes()
    miss=[tuple(map(int,l.split())) for l in (wd/"miss").read_text().splitlines()]
    print("basis/count SHA256",sha256(raw).hexdigest(),
          "exact fan certificate SHA256",sha256((wd/"fan").read_bytes()).hexdigest(),
          "unsettled generators",len(miss),"unsettled support orbits",len({i for i,*_ in miss}))
    for i,a,b,c,val in miss[:8]:
        p=P[list(reps[i])].astype(int)*np.array([a,b,c])[:,None]
        q,r=divmod(int(p.sum()),8); assert r==0
        print("unsettled",reps[i],(a,b,c),"lambda,mu,nu",p[0].tolist(),p[1].tolist(),
              (q-p[2,::-1]).tolist(),"count or timeout flag",val)
```

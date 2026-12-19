```python
import math
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

import networkx as nx
import numpy as np

# Symbolic 5x5 search. Each branch blocks a feasible-margin candidate by its
# first violated rectangle cut. Domain-specific uniform lower bounds trim the
# cut lists, especially for dense matrices. In the full domain use the proved
# deletion bounds (4x5 <=76, 4x4 <=73 for an avoider). Timeouts never close a
# class. Try simpler intervals first, then unrestricted supports and entries.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,5>;
constexpr int M=31,N=961;
struct Box {short lo[N]{},hi[N]{};};
struct Rel {short a,b,c;};
struct Cut {short q,l;};
struct Info {bool built=false,impossible=false;vector<Cut> cs;};
struct Cl {P lo,hi;vector<int> valid;};
vector<P> V;
vector<array<int,32>> sub;
vector<Rel> rel;
vector<pair<int,int>> ord;
vector<Info> memo;
vector<Cl> cls;
vector<int> rs,cs;
int L,H,T=81,answer[25],nm;
long long nodes,prunes,incon,done,skipped,rootcount,price;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double stop,localstop;
int id(int i,int j){return (i-1)*31+j-1;}
int pc(int i){return __builtin_popcount((unsigned)i);}
void init(){
    for(int i=1;i<=31;i++)for(int j=1;j<=31;j++){
        for(int p=(i-1)&i;p;p=(p-1)&i)if(p<(i^p))
            rel.push_back({(short)id(p,j),(short)id(i^p,j),(short)id(i,j)});
        for(int p=(j-1)&j;p;p=(p-1)&j)if(p<(j^p))
            rel.push_back({(short)id(i,p),(short)id(i,j^p),(short)id(i,j)});
        for(int k=1;k<3;k++){
            if(j==31&&(i&(3<<k))==(2<<k))ord.push_back({id(i^(3<<k),31),id(i,31)});
            if(i==31&&(j&(3<<k))==(2<<k))ord.push_back({id(31,j^(3<<k)),id(31,j)});
        }
    }
}
void makev(P r,int pos,int left){
    if(pos==5){
        if(!left)V.push_back(r);
        return;
    }
    for(int x=r[pos];x<=min(left,5*H);x+=8){
        P t=r;t[pos]=x;makev(t,pos+1,left-x);
    }
}
Info& info(int i,int j){
    Info &p=memo[i*nm+j];
    if(p.built)return p;
    p.built=true;
    for(int a=1;a<32;a++)for(int b=1;b<32;b++){
        int l=sub[i][a]+sub[j][b]-48, u=pc(a),v=pc(b), area=u*v;
        if(l<=max(area*L,T-(25-area)*H))continue;
        if(l>min(area*H,T-(25-area)*L)){
            p.impossible=true;p.cs.clear();return p;
        }
        bool keep=true;
        for(int k=0;k<5;k++){
            int r=V[i][k],c=V[j][k];
            if((a>>k&1)?(!r||r<L*v):r>=H*v)keep=false;
            if((b>>k&1)?(!c||c<L*u):c>=H*u)keep=false;
        }
        if(keep)p.cs.push_back({(short)id(a,b),(short)l});
    }
    return p;
}
bool prop(Box &x){
    bool ch=true;
    while(ch){
        ch=false;
        auto lower=[&](int a,int l){if(x.lo[a]<l){x.lo[a]=l;ch=true;}};
        auto upper=[&](int a,int u){if(x.hi[a]>u){x.hi[a]=u;ch=true;}};
        for(auto [a,b,c]:rel){
            lower(c,x.lo[a]+x.lo[b]);upper(c,x.hi[a]+x.hi[b]);
            if(x.lo[c]>x.hi[c])return false;
            lower(a,x.lo[c]-x.hi[b]);upper(a,x.hi[c]-x.lo[b]);
            if(x.lo[a]>x.hi[a])return false;
            lower(b,x.lo[c]-x.hi[a]);upper(b,x.hi[c]-x.lo[a]);
            if(x.lo[b]>x.hi[b])return false;
        }
        for(auto [a,b]:ord){
            lower(a,x.lo[b]);upper(b,x.hi[a]);
            if(x.lo[a]>x.hi[a]||x.lo[b]>x.hi[b])return false;
        }
    }
    return true;
}
void classes(P f,int pos){
    if(pos<5){
        for(int t=0;t<=5*H/8;t++){
            if((pos==2||pos==3)&&t>f[pos-1])continue;
            f[pos]=t;classes(f,pos+1);
        }
        return;
    }
    Cl c;int a=0,b=0;
    for(int i=0;i<5;i++){
        c.lo[i]=max({5,5*L,8*f[i]});c.hi[i]=min(5*H,8*f[i]+7);
        if(c.lo[i]>c.hi[i])return;
        a+=c.lo[i];b+=c.hi[i];
    }
    if(a>T||b<T)return;
    for(int r=0;r<nm;r++){
        bool valid=true;
        for(int i=0;i<5;i++)if(V[r][i]>c.hi[i])valid=false;
        if(valid)c.valid.push_back(r);
    }
    cls.push_back(move(c));
}
vector<int> rankm(const Box &x,const vector<int>& ids,bool row){
    int lo[5],hi[5],mid[5],s=0;
    for(int i=0;i<5;i++){
        int q=row?id(1<<i,31):id(31,1<<i);
        lo[i]=x.lo[q];hi[i]=x.hi[q];s+=(mid[i]=lo[i]+hi[i]);
    }
    vector<pair<int,int>> z;
    for(int a:ids){
        int cost=0;bool ok=true;
        for(int i=0;i<5;i++){
            int v=V[a][i],d=abs(s*v-48*mid[i]);
            if(v>hi[i]){ok=false;break;}
            cost+=d+5*s*max(0,v-lo[i]);
        }
        if(ok)z.push_back({cost,a});
    }
    sort(z.begin(),z.end());
    vector<int> out;for(auto p:z)out.push_back(p.second);return out;
}
int dfs(Box &x){
    ++nodes;
    if((nodes&63)==0&&sec()>localstop)return -1;
    if(!prop(x)){incon++;return 0;}
    auto rv=rankm(x,rs,true),cv=rankm(x,cs,false);
    int best=2000,quality=-1,br=-1,bc=-1;
    int depth=0,limit=max(rv.size(),cv.size());
    // Increasing squares: never stop until an unblocked pair has been found
    // or all pairs have been considered. Any one chosen pair gives sound cuts.
    for(int rad=0;rad<limit;rad++){
        for(int a=0;a<=rad&&a<(int)rv.size();a++){
            int b0=(a==rad?0:rad);
            for(int b=b0;b<=rad&&b<(int)cv.size();b++){
                auto &p=info(rv[a],cv[b]);
                if(p.impossible)continue;
                int n=0,s=0;bool blocked=false;
                for(auto [q,l]:p.cs){
                    if(x.hi[q]<l){blocked=true;break;}
                    if(x.lo[q]<l){n++;s+=x.hi[q]-l+1;}
                }
                if(blocked)continue;
                if(!n){prunes++;return 0;}
                if(n<best||(n==best&&s>quality)){best=n;quality=s;br=rv[a];bc=cv[b];}
            }
        }
        if(br>=0&&rad>=((best<=3)?3:10))break;
    }
    if(br>=0){
        vector<Cut> cand;
        for(auto e:info(br,bc).cs)if(x.lo[e.q]<e.l)cand.push_back(e);
        sort(cand.begin(),cand.end(),[&](Cut a,Cut b){
            return (a.l-x.lo[a.q])*(x.hi[b.q]-x.lo[b.q]+1)<
                   (b.l-x.lo[b.q])*(x.hi[a.q]-x.lo[a.q]+1);
        });
        for(auto [q,l]:cand){
            if(x.hi[q]<l)return dfs(x);
            if(x.lo[q]>=l)continue;
            Box y=x;y.hi[q]=l-1;
            int k=dfs(y);if(k)return k;
            x.lo[q]=l;
            if(cand.size()>2&&!prop(x)){incon++;return 0;}
        }
        return 0;
    }
    int q=-1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int z=id(1<<i,1<<j);
        if(x.lo[z]<x.hi[z]&&(q<0||x.hi[z]-x.lo[z]>x.hi[q]-x.lo[q]))q=z;
    }
    if(q<0){
        int n=0;for(int i=0;i<5;i++)for(int j=0;j<5;j++)n+=(answer[5*i+j]=x.lo[id(1<<i,1<<j)]);
        if(n!=T)abort();
        return 1;
    }
    Box y=x;int mid=(x.hi[q]+x.lo[q])/2;y.hi[q]=mid;
    int k=dfs(y);if(k)return k;x.lo[q]=mid+1;return dfs(x);
}
int run(int lo,int hi,double budget){
    L=lo;H=hi;stop=sec()+budget;
    V.clear();sub.clear();memo.clear();cls.clear();
    nodes=prunes=incon=done=skipped=0;
    for(int t=0;t<8;t++)makev({(8-t)%8,t,t,t,(16-2*t)%8},0,48);
    nm=V.size();memo.resize(nm*nm);
    for(auto &v:V){
        array<int,32> a{};
        for(int i=1;i<32;i++)a[i]=a[i&(i-1)]+v[__builtin_ctz((unsigned)i)];
        sub.push_back(a);
    }
    classes(P{},0);
    Box root;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int area=pc(i)*pc(j),q=id(i,j);
        root.lo[q]=max(area*L,T-(25-area)*H);root.hi[q]=min(area*H,T-(25-area)*L);
        if(pc(i)>=4&&pc(j)>=4&&area<25)
            root.hi[q]=min<int>(root.hi[q],area==16?73:76);
    }
    rootcount=cls.size()*(cls.size()+1)/2;
    for(int a=0;a<(int)cls.size();a++)for(int b=0;b<=a;b++){
        if(sec()>stop)return -1;
        Box x=root;
        for(int i=0;i<5;i++){
            int q=id(1<<i,31),z=id(31,1<<i);
            x.lo[q]=cls[a].lo[i];x.hi[q]=cls[a].hi[i];
            x.lo[z]=cls[b].lo[i];x.hi[z]=cls[b].hi[i];
        }
        rs=cls[a].valid;cs=cls[b].valid;
        localstop=min(stop,sec()+1.0);
        int k=dfs(x);if(k==1)return 1;
        if(k<0)skipped++;else done++;
    }
    return skipped?-1:0;
}
int main(){
    init();
    struct Test{int l,h;double s;};
    for(auto [l,h,s]:vector<Test>{{2,4,10},{2,5,20},{2,7,45},{0,4,45},{1,5,40},{0,7,75}}){
        int k=run(l,h,s);
        printf("cell bounds [%d,%d] %s: closed %lld/%lld floor-class pairs, local timeouts %lld, nodes %lld, common-margin leaves %lld, inconsistent prunes %lld, elapsed %.3fs\n",
               l,h,k<0?"PARTIAL":k?"AVOID":"CLOSED",done,rootcount,skipped,nodes,prunes,incon,sec());
        if(k==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");}
        fflush(stdout);
        if(k==1)break;
    }
}
'''
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"symbolic")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],capture_output=True,text=True,check=True,timeout=260)
print(job.stdout,flush=True)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def comp(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for a in comp(n-i,d-1):
                yield (i,)+a
@lru_cache(None)
def margins(q):
    v=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for a in comp((6*q-int(b.sum()))//q,5):
            v.append(b+q*np.array(a))
    v=np.array(v)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    return v,v@B.T
def check(H,q):
    v,sub=margins(q)
    ci=np.flatnonzero(np.all(v<=H.sum(0),axis=1))
    hj=H@B.T
    count,first=0,None
    for i in np.flatnonzero(np.all(v<=H.sum(1),axis=1)):
        ub=np.minimum(v[i,:,None],hj).sum(0)
        js=ci[np.all(sub[ci]<=ub,axis=1)]
        count+=len(js)
        if first is None and len(js):
            first=(v[i],v[js[0]])
    if first is None:
        return 0,None
    r,c=first
    g=nx.DiGraph()
    for i in range(5):
        g.add_edge(10,i,capacity=int(r[i]))
        g.add_edge(5+i,11,capacity=int(c[i]))
        for j in range(5):
            g.add_edge(i,5+j,capacity=int(H[i,j]))
    f,flow=nx.maximum_flow(g,10,11)
    x=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return count,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))
for line in job.stdout.splitlines():
    if line.startswith("AVOID "):
        h=np.array(list(map(int,line.split()[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and check(h,8)==(0,None)
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for k in range(25):
            M=2*h+1
            M.flat[k]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(k,5),"feasible pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```

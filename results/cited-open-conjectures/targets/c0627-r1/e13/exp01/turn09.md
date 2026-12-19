```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

import networkx as nx
import numpy as np

# Canonicalize by sorting ALL five physical degrees on both sides. Unlike
# sorting just the three middle degrees, this must track which physical
# positions are A[0] and A[4]. There are 20 assignments per side. A single
# cut tree now handles 400 labellings; a feasible physical margin can certify
# many of them at once. In particular a pair of t=0 margins certifies all.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,5>;
using U=uint32_t;
using Labs=array<U,20>;
constexpr int M=31,N=961;
constexpr U ALL=(1u<<20)-1;
int pc(U x){return __builtin_popcount(x);}
int id(int i,int j){return (i-1)*31+j-1;}
int bit(U i){return __builtin_ctz(i);}
struct Box{short lo[N]{},hi[N]{};};
struct Edge{short a,b,c;};
struct Cut{short z,t;};
struct Info{bool bad=false;vector<Cut> cuts;};
struct Margin{P v;U labs;array<short,32>s{};};
struct Cl{P lo,hi;vector<int> valid;};
vector<Edge> edges;
vector<pair<short,short>> orderings;
vector<int> adj[N],oadj[N];
vector<Margin> marg;
vector<Cl> cls;
vector<int> rowids,colids;
vector<P> lab;
unordered_map<long long,Info> cache;
int result[25],la,lb;
long long nodes,emptyboxes,covered,universals,solos,completed=0,skips=0;
auto beginT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
double deadline,subdeadline;
void init(){
    P p={0,1,2,3,4};
    do{if(p[1]<p[2]&&p[2]<p[3])lab.push_back(p);}while(next_permutation(p.begin(),p.end()));
    map<P,U> all;
    for(int t=0;t<8;t++){
        P b={(8-t)%8,t,t,t,(16-2*t)%8};
        for(int i=b[0];i<=35;i+=8)for(int j=b[1];j<=35;j+=8)
        for(int k=b[2];k<=35;k+=8)for(int l=b[3];l<=35;l+=8){
            int d=48-i-j-k-l;if(d<0||d>35||d%8!=b[4])continue;
            P v={i,j,k,l,d};
            for(int a=0;a<20;a++){
                P w;for(int u=0;u<5;u++)w[lab[a][u]]=v[u];
                all[w]|=1u<<a;
            }
        }
    }
    for(auto &[v,mask]:all){
        Margin x{v,mask,{}};
        for(int m=1;m<=31;m++)x.s[m]=x.s[m&(m-1)]+v[bit(m)];
        marg.push_back(x);
    }
    for(int i=1;i<=31;i++)for(int j=1;j<=31;j++){
        for(int a=(i-1)&i;a;a=(a-1)&i)if(a<(a^i))
            edges.push_back({(short)id(a,j),(short)id(i^a,j),(short)id(i,j)});
        for(int a=(j-1)&j;a;a=(a-1)&j)if(a<(a^j))
            edges.push_back({(short)id(i,a),(short)id(i,j^a),(short)id(i,j)});
        for(int k=0;k<4;k++){
            if(j==31&&(i&(3<<k))==(2<<k))orderings.push_back({id(i^(3<<k),31),id(i,31)});
            if(i==31&&(j&(3<<k))==(2<<k))orderings.push_back({id(31,j^(3<<k)),id(31,j)});
        }
    }
    for(int e=0;e<(int)edges.size();e++){
        auto [a,b,c]=edges[e];adj[a].push_back(e);adj[b].push_back(e);adj[c].push_back(e);
    }
    for(int e=0;e<(int)orderings.size();e++){
        auto [a,b]=orderings[e];oadj[a].push_back(e);oadj[b].push_back(e);
    }
}
// Incremental bounds-consistency, propagating only changed rectangles.
bool prop(Box &x,int init){
    short q[1024];bool in[N]{};int h=0,t=0;
    auto push=[&](int a){if(!in[a]){in[a]=true;q[t++&1023]=a;}};
    if(init<0){for(int a=0;a<N;a++)push(a);}else push(init);
    auto low=[&](int a,int l){if(x.lo[a]<l){x.lo[a]=l;push(a);}};
    auto high=[&](int a,int l){if(x.hi[a]>l){x.hi[a]=l;push(a);}};
    while(h!=t){
        int z=q[h++&1023];in[z]=false;
        if(x.lo[z]>x.hi[z])return false;
        for(int e:adj[z]){
            auto [a,b,c]=edges[e];
            low(c,x.lo[a]+x.lo[b]);high(c,x.hi[a]+x.hi[b]);
            if(x.lo[c]>x.hi[c])return false;
            low(a,x.lo[c]-x.hi[b]);high(a,x.hi[c]-x.lo[b]);
            if(x.lo[a]>x.hi[a])return false;
            low(b,x.lo[c]-x.hi[a]);high(b,x.hi[c]-x.lo[a]);
            if(x.lo[b]>x.hi[b])return false;
        }
        for(int e:oadj[z]){
            auto [a,b]=orderings[e];low(a,x.lo[b]);high(b,x.hi[a]);
            if(x.lo[a]>x.hi[a]||x.lo[b]>x.hi[b])return false;
        }
    }
    return true;
}
void classes(P f,int pos){
    if(pos<5){
        for(int i=0;i<=(pos?f[pos-1]:4);i++){f[pos]=i;classes(f,pos+1);}
        return;
    }
    Cl c;int sl=0,sh=0;
    for(int i=0;i<5;i++){
        sl+=(c.lo[i]=max(5,8*f[i]));sh+=(c.hi[i]=min(35,8*f[i]+7));
    }
    if(sl>81||sh<81)return;
    for(int k=0;k<(int)marg.size();k++){
        bool ok=true;for(int i=0;i<5;i++)if(marg[k].v[i]>c.hi[i])ok=false;
        if(ok)c.valid.push_back(k);
    }
    cls.push_back(move(c));
}
Info& info(int r,int c){
    long long key=(long long)r*marg.size()+c;
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    Info &f=cache[key];auto &R=marg[r],&C=marg[c];
    for(int i=1;i<=31;i++)for(int j=1;j<=31;j++){
        int a=pc(i),b=pc(j),t=R.s[i]+C.s[j]-48;
        if(t<=max(0,81-7*(25-a*b)))continue;
        if(t>7*a*b){f.bad=true;f.cuts.clear();return f;}
        bool keep=true;
        for(int k=0;k<5;k++){
            if((i>>k&1)?!R.v[k]:R.v[k]>=7*b)keep=false;
            if((j>>k&1)?!C.v[k]:C.v[k]>=7*a)keep=false;
        }
        if(keep)f.cuts.push_back({(short)id(i,j),(short)t});
    }
    return f;
}
int cardinal(const Labs &l){int n=0;for(U u:l)n+=pc(u);return n;}
Labs compatible(const Labs &l,int r,int c){
    Labs t{};
    for(U u=marg[r].labs;u;u&=u-1)t[bit(u)]=l[bit(u)]&marg[c].labs;
    return t;
}
vector<int> rankm(const Box &x,bool row,int a,bool broad){
    const vector<int> &ids=row?rowids:colids;
    int lo[5],hi[5],mid[5],s=0;
    for(int j=0;j<5;j++){
        int z=row?id(1<<j,31):id(31,1<<j);
        lo[j]=x.lo[z];hi[j]=x.hi[z];s+=(mid[j]=lo[j]+hi[j]);
    }
    vector<pair<int,int>> scored;
    for(int i:ids){
        auto &m=marg[i];if(!(m.labs>>a&1)||(broad&&m.labs!=ALL))continue;
        int cost=0;bool ok=true;
        for(int k=0;k<5;k++){
            int v=m.v[k];if(v>hi[k]){ok=false;break;}
            cost+=abs(s*v-48*mid[k])+4*s*max(0,v-lo[k]);
        }
        if(ok)scored.push_back({cost,i});
    }
    sort(scored.begin(),scored.end());
    vector<int> out;for(auto p:scored)out.push_back(p.second);return out;
}
struct Choice{int r=-1,c=-1,n=99999,cov=0,quality=-1;};
int dfs(Box &x,Labs labs,int changed){
    nodes++;
    if((nodes&63)==0&&sec()>subdeadline)return -1;
    if(changed!=-2&&!prop(x,changed)){emptyboxes++;return 0;}
    while(true){
        int nlab=cardinal(labs);if(!nlab)return 0;
        int a=0;while(!labs[a])a++;int b=bit(labs[a]);
        Choice best;
        auto inspect=[&](int r,int c){
            auto &f=info(r,c);if(f.bad)return;
            int n=0,quality=0;
            for(auto [z,t]:f.cuts){
                if(x.hi[z]<t)return;
                if(x.lo[z]<t){n++;quality+=x.hi[z]-t+1;}
            }
            int cov=cardinal(compatible(labs,r,c));
            // Approximate cost of branching per covered assignment.
            int weight=n?(n+1)*(n+1):0,prev=best.n<2000?(best.n+1)*(best.n+1):10000000;
            if(!best.n)prev=0;
            if(best.r<0||weight*(long long)best.cov<prev*(long long)cov||
               (weight*(long long)best.cov==prev*(long long)cov&&quality>best.quality))
                best={r,c,n,cov,quality};
        };
        // Most useful when many label assignments remain: try common t=0
        // physical margins first, regardless of how the labels were assigned.
        if(nlab>1){
            auto rr=rankm(x,true,a,true),cc=rankm(x,false,b,true);
            for(int i=0;i<min(10,(int)rr.size())&&best.n;i++)
                for(int j=0;j<min(10,(int)cc.size())&&best.n;j++)inspect(rr[i],cc[j]);
        }
        if(best.n){
            auto rr=rankm(x,true,a,false),cc=rankm(x,false,b,false);
            int radmax=max(rr.size(),cc.size());
            for(int d=0;d<radmax&&best.n;d++){
                for(int i=0;i<=d&&i<(int)rr.size()&&best.n;i++)
                    for(int j=(i==d?0:d);j<=d&&j<(int)cc.size()&&best.n;j++)inspect(rr[i],cc[j]);
                if(best.r>=0&&d>=((best.n<=2)?3:8))break;
            }
        }
        if(best.r<0){
            // Every pair for (a,b) is blocked already. Complete a concrete
            // integer matrix before claiming avoidance for this labelling.
            int z=-1;
            for(int i=0;i<5;i++)for(int j=0;j<5;j++){
                int k=id(1<<i,1<<j);
                if(x.lo[k]<x.hi[k]&&(z<0||x.hi[k]-x.lo[k]>x.hi[z]-x.lo[z]))z=k;
            }
            if(z<0){
                for(int i=0;i<5;i++)for(int j=0;j<5;j++)
                    result[5*i+j]=x.lo[id(1<<lab[a][i],1<<lab[b][j])];
                la=a;lb=b;return 1;
            }
            int mid=(x.lo[z]+x.hi[z])/2;Box y=x;y.hi[z]=mid;
            int k=dfs(y,labs,z);if(k)return k;x.lo[z]=mid+1;return dfs(x,labs,z);
        }
        Labs yes=compatible(labs,best.r,best.c),no=labs;
        for(int i=0;i<20;i++)no[i]&=~yes[i];
        if(!best.n){
            covered+=best.cov;
            if(best.cov==nlab){universals++;return 0;}
            labs=no;continue;
        }
        // If a narrow label-specific pair was chosen, separate labels rather
        // than forcing unrelated labellings to duplicate all these branches.
        if(best.cov*2<nlab){
            Box untouched=x;
            int k=dfs(untouched,no,-2);if(k)return k;
            labs=yes;no.fill(0);solos++;
        }
        vector<Cut> cuts;
        for(auto e:info(best.r,best.c).cuts)if(x.lo[e.z]<e.t)cuts.push_back(e);
        sort(cuts.begin(),cuts.end(),[&](Cut a,Cut b){
            return (a.t-x.lo[a.z])*(x.hi[b.z]-x.lo[b.z]+1)<
                   (b.t-x.lo[b.z])*(x.hi[a.z]-x.lo[a.z]+1);
        });
        for(auto [z,t]:cuts){
            if(x.hi[z]<t)return dfs(x,labs,-2);
            if(x.lo[z]>=t)continue;
            Box y=x;y.hi[z]=t-1;
            int k=dfs(y,labs,z);if(k)return k;
            x.lo[z]=t;
            if(!prop(x,z)){emptyboxes++;return 0;}
        }
        labs=no;
    }
}
int main(){
    init();classes(P{},0);
    printf("physical margins %zu; sorted side classes %zu; transpose-reduced class pairs %zu\n",
           marg.size(),cls.size(),cls.size()*(cls.size()+1)/2);fflush(stdout);
    Box root;
    for(int i=1;i<=31;i++)for(int j=1;j<=31;j++){
        int ar=pc(i)*pc(j),z=id(i,j);
        root.lo[z]=max(0,81-7*(25-ar));root.hi[z]=min(81,7*ar);
        if(pc(i)>=4&&pc(j)>=4&&ar<25)root.hi[z]=min<int>(root.hi[z],ar==16?73:76);
    }
    vector<pair<int,int>> tasks;
    for(int a=0;a<(int)cls.size();a++)for(int b=0;b<=a;b++)tasks.push_back({a,b});
    Labs all;all.fill(ALL);deadline=sec()+236;
    vector<int> unresolved,finished;
    for(int k=0;k<(int)tasks.size();k++)unresolved.push_back(k);
    for(double slice:{0.12,0.65,3.0,12.0,50.0,236.0}){
        vector<int> remaining;
        for(int k:unresolved){
            if(sec()>=deadline){remaining.push_back(k);continue;}
            auto [a,b]=tasks[k];cache.clear();
            Box x=root;
            for(int i=0;i<5;i++){
                int u=id(1<<i,31),v=id(31,1<<i);
                x.lo[u]=cls[a].lo[i];x.hi[u]=cls[a].hi[i];
                x.lo[v]=cls[b].lo[i];x.hi[v]=cls[b].hi[i];
            }
            rowids=cls[a].valid;colids=cls[b].valid;
            subdeadline=min(deadline,sec()+slice);
            int ans=dfs(x,all,-1);
            if(ans==1){
                printf("AVOID");for(int x:result)printf(" %d",x);puts("");return 0;
            }
            if(ans<0)remaining.push_back(k);else finished.push_back(k);
        }
        unresolved.swap(remaining);
        printf("slice %.2f: closed %zu/%zu, unresolved %zu; nodes %lld; labels certified at common-pair leaves %lld; inconsistent prunes %lld; elapsed %.2f\n",
               slice,finished.size(),tasks.size(),unresolved.size(),nodes,covered,emptyboxes,sec());
        fflush(stdout);
        if(unresolved.empty()||sec()>=deadline)break;
    }
    printf("UNRESOLVED class-pair indices:");
    for(int k:unresolved)printf(" %d",k);puts("");
}
'''
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"physical_classes")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],capture_output=True,text=True,check=True,timeout=255)
print(job.stdout,flush=True)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def comp(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comp(n-i,d-1):
                yield (i,)+z
@lru_cache(None)
def margins(q):
    v=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comp((6*q-int(b.sum()))//q,5):
            v.append(b+q*np.array(z))
    v=np.array(v)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    return v,v@B.T
def check(H,q):
    v,s=margins(q)
    ci=np.flatnonzero(np.all(v<=H.sum(0),axis=1))
    hj=H@B.T
    count,first=0,None
    for i in np.flatnonzero(np.all(v<=H.sum(1),axis=1)):
        ub=np.minimum(v[i,:,None],hj).sum(0)
        js=ci[np.all(s[ci]<=ub,axis=1)]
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
        print("independent exact N48=0, h =",h.tolist(),flush=True)
        for i in range(25):
            M=2*h+1
            M.flat[i]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(i,5),"feasible margin pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```

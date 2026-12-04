```python
from pathlib import Path
import pickle, subprocess, time
from collections import Counter

w = Path("/tmp/eight9_xvfkz734")
with (w/"maps.pkl").open("rb") as f:
    levels = pickle.load(f)
maps = [p for n in (4,8,12) for p in levels[n]]
(w/"input").write_text("".join(str(len(p))+" "+" ".join(map(str,p))+"\n" for p in maps))

(w/"enum.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;

struct Core {
    int D,N,E,F,id;
    int p[36], edge[36], face[36], u[18],v[18],a[18],b[18],x[18]{};
    bool zero[18]{};
    vector<array<int,18>> syms;
    vector<int> tri[18];
    int budget[56],rem[8],ord[18],dl[18],dr[18],L=0;
    uint64_t raw=0,orbit=0,simple=0,pos=0;
    int rot(int d,int s=1) {return 3*(d/3)+(d%3+s+3)%3;}
    void init(){
        N=D/3; E=D/2; F=0;
        fill(face,face+D,-1);
        for(int i=0;i<D;i++) if(face[i]<0){
            int d=i; do {face[d]=F; d=rot(p[d]);}while(d!=i); F++;
        }
        assert(F==2+N/2);
        for(int i=0,j=0;i<D;i++)if(i<p[i]){
            edge[i]=edge[p[i]]=j; u[j]=i/3;v[j]=p[i]/3;
            a[j]=face[i];b[j]=face[p[i]]; assert(a[j]!=b[j]);j++;
        }
        for(int d=0;d<D;d++)for(int s:{1,-1}){
            int im[36],q[36];fill(im,im+D,-1);
            im[0]=d;q[0]=0;int t=1;bool ok=true;
            for(int j=0;j<t && ok;j++){
                int h=q[j], g=im[h];
                for(int k=0;k<2;k++){
                    int l=k?p[h]:rot(h), y=k?p[g]:rot(g,s);
                    if(im[l]<0){im[l]=y;q[t++]=l;}
                    else if(im[l]!=y)ok=false;
                }
            }
            if(!ok)continue;
            assert(t==D);
            array<int,18> perm{};
            bool nontriv=false;
            for(int h=0;h<D;h++){perm[edge[h]]=edge[im[h]];nontriv|=edge[h]!=edge[im[h]];}
            if(nontriv && find(syms.begin(),syms.end(),perm)==syms.end())syms.push_back(perm);
        }
        // If a shore vertex spends its entire degree inside a triple,
        // none of the triple's budget remains for the opposite pair.
        bool changed;
        do{
            changed=false;
            int nb[8]={};
            for(int i=0;i<E;i++)if(!zero[i]){nb[a[i]]|=1<<b[i];nb[b[i]]|=1<<a[i];}
            for(int i=0;i<E;i++)if(!zero[i])for(int j=0;j<F;j++)
                if(j!=a[i]&&j!=b[i] && !(nb[j]&~((1<<a[i])|(1<<b[i])))){
                    zero[i]=true;changed=true;break;
                }
        }while(changed);
        int ti=0;
        for(int i=0;i<F;i++)for(int j=i+1;j<F;j++)for(int k=j+1;k<F;k++){
            vector<int> es;
            int mask=(1<<i)|(1<<j)|(1<<k),pairs=0;
            for(int h=0;h<E;h++)if(!zero[h]&&(mask>>a[h]&1)&&(mask>>b[h]&1)){
                es.push_back(h);
                pairs|=1<<(a[h]+b[h]-2*i); // distinct sums on these three pairs
            }
            if(__builtin_popcount((unsigned)pairs)==3){
                for(int h:es)tri[h].push_back(ti);
                budget[ti++]=9;
            }
        }
        int deg[8]={}; bool used[18]={};
        for(int i=0;i<E;i++)if(!zero[i]){deg[a[i]]++;deg[b[i]]++;}
        while(true){
            int pick=-1,score=-1000000;
            for(int i=0;i<E;i++)if(!zero[i]&&!used[i]){
                int m=min(deg[a[i]],deg[b[i]]),M=max(deg[a[i]],deg[b[i]]);
                int val=-100*m-6*M+(int)tri[i].size();
                if(val>score){pick=i;score=val;}
            }
            if(pick<0)break;
            int i=pick;used[i]=true;ord[L]=i;
            dl[L]=--deg[a[i]];dr[L]=--deg[b[i]];L++;
        }
        fill(rem,rem+F,9);
    }
    bool issimple(){
        int par[12];for(int i=0;i<N;i++)par[i]=i;
        auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
        for(int i=0;i<E;i++)if(!x[i])par[root(u[i])]=root(v[i]);
        int nb[12]={};
        for(int i=0;i<E;i++)if(x[i]==1||x[i]==2){
            int l=root(u[i]),r=root(v[i]);
            if(l==r)return false;
            if(x[i]==1){
                if(nb[l]>>r&1)return false;
                nb[l]|=1<<r;nb[r]|=1<<l;
            }
        }
        return true;
    }
    template<class Callback> void dfs(int depth,Callback &cb){
        if(depth==L){
            for(int j=0;j<F;j++)if(rem[j])return;
            raw++;
            for(auto &g:syms){
                for(int j=0;j<L;j++){
                    int i=ord[j];
                    if(x[i]<x[g[i]])break;
                    if(x[i]>x[g[i]])return;
                }
            }
            orbit++; if(!issimple())return;
            simple++;
            bool positive=true;
            for(int i=0;i<E;i++)positive&=x[i]>0;
            pos+=positive;
            cb(*this);
            return;
        }
        int i=ord[depth],l=a[i],r=b[i];
        int lo=0,hi=min(rem[l],rem[r]);
        if(!dl[depth])lo=max(lo,rem[l]);
        if(!dr[depth])lo=max(lo,rem[r]);
        for(int j:tri[i])hi=min(hi,budget[j]);
        for(int h=lo;h<=hi;h++){
            x[i]=h;rem[l]-=h;rem[r]-=h;
            for(int j:tri[i])budget[j]-=h;
            dfs(depth+1,cb);
            for(int j:tri[i])budget[j]+=h;
            rem[l]+=h;rem[r]+=h;
        }
    }
};
''')
(w/"count.cpp").write_text(r'''
#include "enum.hpp"
int main(){
    int D,id=0;
    while(scanf("%d",&D)==1){
        Core c;c.D=D;c.id=id++;
        for(int j=0;j<D;j++)if(scanf("%d",c.p+j)!=1)return 2;
        c.init();auto cb=[](Core&){};c.dfs(0,cb);
        printf("%d %d %d %zu %d %llu %llu %llu %llu\n",c.id,c.N,c.F,c.syms.size()+1,c.E-c.L,
          (unsigned long long)c.raw,(unsigned long long)c.orbit,(unsigned long long)c.simple,(unsigned long long)c.pos);
        fflush(stdout);
    }
}
''')
subprocess.run(["c++","-std=c++17","-O3","count.cpp","-o","count"],cwd=w,check=True)
t=time.monotonic()
with (w/"input").open() as fi,(w/"counts").open("w") as fo:
    try:
        subprocess.run([str(w/"count")],stdin=fi,stdout=fo,timeout=235,check=True)
    except subprocess.TimeoutExpired:
        print("count pass timed out")
rows=[list(map(int,l.split())) for l in (w/"counts").read_text().splitlines()]
print("seconds",round(time.monotonic()-t,2),"maps counted",len(rows))
for n in (4,8,12):
    rr=[r for r in rows if r[1]==n]
    if rr:
        print("N",n,"maps",len(rr),"labeled/orbits/simple-orbits/positive-simple",
              [sum(r[i] for r in rr) for i in (5,6,7,8)],
              "largest simple batch", max((r[7],r[0]) for r in rr))
print("last rows",rows[-3:])
```

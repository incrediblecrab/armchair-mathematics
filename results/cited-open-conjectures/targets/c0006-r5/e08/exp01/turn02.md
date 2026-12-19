```python
import base64, json, os, shutil, subprocess, tempfile, zlib
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
data = json.loads(zlib.decompress(base64.b85decode(payload)))
rows = [(g, w) for g, ws in data for w in ws]
assert len(rows) == 228
inp = "".join(f"{len(g)}\n{' '.join(map(str,g))}\n{' '.join(map(str,w))}\n" for g,w in rows)

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,11>;
int n;
A g,w,core,lo,hi,stride,used,earlier;
array<int,19> path;
vector<unsigned char> failed;
struct Side { A cnt, demand; };
void sides(vector<Side>& out,A& a,int i,int left,int banned){
    if(!left){
        Side s{a,{}};
        for(int x=0;x<n;x++)for(int y=0;y<n;y++)
            if(g[x]>>y&1)s.demand[x]+=a[y];
        out.push_back(s);return;
    }
    if(i==n)return;
    sides(out,a,i+1,left,banned);
    if(!(banned>>i&1)){
        for(int j=1;j<=min(w[i],left);j++){
            a[i]=j;sides(out,a,i+1,left-j,banned|g[i]);
        }
        a[i]=0;
    }
}
bool closure(const A& demand){
    A got{};
    int done=0,limit=0;
    for(int x=0;x<n;x++)if(core[x])limit|=1<<x;
    while(done!=limit){
        int old=done;
        for(int x=0;x<n;x++)if((limit>>x&1)&&!(done>>x&1)&&got[x]>=demand[x]){
            done|=1<<x;
            for(int y=0;y<n;y++)if(!(g[x]>>y&1))got[y]+=core[x];
        }
        if(done==old)return false;
    }
    return true;
}
bool dp(int state,int depth){
    if(depth==19)return true;
    if(failed[state])return false;
    int legal=0;
    for(int x=0;x<n;x++)if(used[x]<core[x]){
        if(earlier[x]>hi[x]){failed[state]=1;return false;}
        if(earlier[x]>=lo[x])legal|=1<<x;
    }
    // A type at its last permissible earlier-blue count has to precede
    // every remaining blue neighbour of that type, including further twins.
    for(int x=0;x<n;x++)if(used[x]<core[x]&&earlier[x]==hi[x]){
        if(core[x]-used[x]>1){failed[state]=1;return false;}
        legal&=g[x]|(1<<x);
    }
    while(legal){
        int x=__builtin_ctz(legal);legal&=legal-1;
        path[depth]=x;used[x]++;
        for(int y=0;y<n;y++)earlier[y]+=!(g[x]>>y&1);
        if(dp(state+stride[x],depth+1))return true;
        for(int y=0;y<n;y++)earlier[y]-=!(g[x]>>y&1);
        used[x]--;
    }
    failed[state]=1;return false;
}
bool order(const Side& L,const Side& R){
    int states=1;
    for(int x=0;x<n;x++){
        stride[x]=states;states*=core[x]+1;
        lo[x]=L.demand[x];hi[x]=-1-R.demand[x];
        for(int y=0;y<n;y++)if(!(g[x]>>y&1))hi[x]+=core[y];
    }
    failed.assign(states,0);used={};earlier={};
    return dp(0,0);
}
bool matching(const Side& L,const Side& R){
    vector<vector<int>> adj;
    int slot[19][19]={},k=0;
    for(int i=0;i<19;i++)for(int j=i+1;j<19;j++)
        if(!(g[path[i]]>>path[j]&1))slot[i][j]=++k;
    for(int i=0;i<19;i++)for(int side=0;side<2;side++){
        vector<int> v;
        for(int j=0;j<19;j++){
            if(!side&&j<i&&slot[j][i])v.push_back(slot[j][i]);
            if(side&&i<j&&slot[i][j])v.push_back(slot[i][j]);
        }
        for(int t=0;t<(side?R:L).demand[path[i]];t++)adj.push_back(v);
    }
    stable_sort(adj.begin(),adj.end(),[](auto& a,auto& b){return a.size()<b.size();});
    vector<int> mate(k+1,-1),seen(k+1,-1);
    for(int i=0;i<(int)adj.size();i++){
        auto augment=[&](auto&& self,int u)->bool{
            for(int v:adj[u])if(seen[v]!=i){
                seen[v]=i;
                if(mate[v]<0||self(self,mate[v])){mate[v]=u;return true;}
            }
            return false;
        };
        if(!augment(augment,i))return false;
    }
    return true;
}
long long ap(const vector<int>& v,int s){
    long long l[30][30]{},r[30][30]{};
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++)l[i][j]=r[i][j]=!(g[v[i]]>>v[j]&1);
    for(int z=3;z<=s;z++)for(int d=29;d>=1;d--)for(int i=0;i+d<30;i++){
        int j=i+d;
        if(g[v[i]]>>v[j]&1)continue;
        long long a=0,b=0;
        for(int h=i+1;h<j;h++){a+=r[h][j];b+=l[i][h];}
        l[i][j]=a;r[i][j]=b;
    }
    long long c=0;for(auto& row:l)for(auto x:row)c+=x;return c;
}
int main(){
    using clock=chrono::steady_clock;
    auto start=clock::now();
    int idx=0,last=0;
    long long sums[9]{};
    while(cin>>n){
        for(int i=0;i<n;i++)cin>>g[i];
        for(int i=0;i<n;i++)cin>>w[i];
        if(last&&last!=n){cout<<"total "<<last;for(auto s:sums)cout<<" "<<s;cout<<endl;fill(sums,sums+9,0);}
        last=n;
        vector<Side> left,right;A a{};
        sides(left,a,0,6,0);sides(right,a,0,5,0);
        long long stat[9]{};
        // Every exterior split gets both one-sided closure tests. For the
        // more expensive joint tests use a fixed, reproducible subsample.
        for(int p=0;p<(int)left.size();p++)for(int q=0;q<(int)right.size();q++){
            const auto &L=left[p],&R=right[q];
            bool ok=true;
            for(int i=0;i<n;i++){core[i]=w[i]-L.cnt[i]-R.cnt[i];ok&=core[i]>=0;}
            if(!ok)continue;
            stat[0]++;
            if(!closure(L.demand))continue;
            stat[1]++;
            if(!closure(R.demand))continue;
            stat[2]++;
            uint32_t hash=uint32_t(idx*1000003u+p*1009u+q);
            hash^=hash>>16;hash*=0x7feb352du;hash^=hash>>15;
            if(hash%257 || chrono::duration<double>(clock::now()-start).count()>204)continue;
            stat[3]++;
            if(!order(L,R))continue;
            stat[4]++;
            if(!matching(L,R))continue;
            stat[5]++;
            vector<int> v;
            for(int i=0;i<n;i++)v.insert(v.end(),L.cnt[i],i);
            v.insert(v.end(),path.begin(),path.end());
            for(int i=0;i<n;i++)v.insert(v.end(),R.cnt[i],i);
            long long c=ap(v,13);
            stat[6]++;stat[7]+=c;
            if(!c){
                int tri=0,red=0;
                for(int i=0;i<30;i++)for(int j=i+1;j<30;j++)if(g[v[i]]>>v[j]&1){
                    red++;for(int h=0;h<i;h++)tri+=(g[v[h]]>>v[i]&1)&&(g[v[h]]>>v[j]&1);
                }
                assert(!tri&&red==171);
                cout<<"WITNESS graph "<<idx<<" red "<<red<<" triangles "<<tri<<" AP13 "<<c<<" word ";
                for(int x:v)cout<<"0123456789A"[x];cout<<endl;return 0;
            }
        }
        stat[8]=(stat[2]!=0);
        for(int i=0;i<9;i++)sums[i]+=stat[i];
        if(idx%25==0){
            cout<<"graph "<<idx<<" exterior options "<<left.size()<<" "<<right.size()<<" stats";
            for(auto s:stat)cout<<" "<<s;cout<<endl;
        }
        idx++;
    }
    cout<<"total "<<last;for(auto s:sums)cout<<" "<<s;cout<<endl;
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as d:
        source, exe = Path(d)/"search.cpp", Path(d)/"search"
        source.write_text(src)
        subprocess.run([cc, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        print("columns: disjoint, left-closure, both-closures, sampled, joint-DP, first-order-matching, AP-evaluated, summed-AP13, graphs-with-closure-survivor", flush=True)
        subprocess.run([str(exe)], input=inp, text=True, check=True, timeout=274)
else:
    from itertools import combinations_with_replacement
    for g, ws in data:
        w=ws[0]
        def sides(k):
            for t in combinations_with_replacement(range(len(w)),k):
                if all(t.count(x)<=w[x] and not any(g[x]>>y&1 for y in t) for x in set(t)):
                    yield tuple(t.count(x) for x in range(len(w)))
        ls,rs=list(sides(6)),list(sides(5))
        def closes(c,d):
            done=set()
            while True:
                add={i for i in range(len(w)) if c[i] and i not in done and
                     sum(c[j] for j in done if not (g[i]>>j&1))>=sum(d[j] for j in range(len(w)) if g[i]>>j&1)}
                if not add:return all(not t or i in done for i,t in enumerate(c))
                done|=add
        total=survive=0
        for l in ls:
            for r in rs:
                c=[a-b-e for a,b,e in zip(w,l,r)]
                if min(c)<0:continue
                total+=1
                survive+=closes(c,l) and closes(c,r)
        print("pure-Python first orbit",g,w,"disjoint/both-closures",total,survive)
```

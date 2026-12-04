```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
rows = [(g,w) for g,ws in json.loads(zlib.decompress(base64.b85decode(payload))) for w in ws]
inp = ''.join(f"{len(g)} {' '.join(map(str,g))} {' '.join(map(str,w))}\n" for g,w in rows)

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
using U=uint64_t;
struct Side{A c;int code;};
struct Job{int id,n;A g;vector<int> l,c,r;};
vector<Job> jobs;
A w,g,step,degree;
int n;
void sides(vector<Side>& v,A& a,int x,int k,int forbidden,int code){
    if(!k){v.push_back({a,code});return;}
    if(x==n)return;
    sides(v,a,x+1,k,forbidden,code);
    if(!(forbidden>>x&1)){
        for(int t=1;t<=min(w[x],k);t++){
            a[x]=t;sides(v,a,x+1,k-t,forbidden|g[x],code+t*step[x]);
        }
        a[x]=0;
    }
}
vector<int> expand(const A& a){
    vector<int> v;
    for(int x=0;x<n;x++)v.insert(v.end(),a[x],x);
    return v;
}
uint32_t mix(uint32_t x){
    x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);
}
long long totals[2][4]{};
void graph(int id){
    int S=1;for(int x=0;x<n;x++){step[x]=S;S*=w[x]+1;}
    degree={};
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(g[x]>>y&1)degree[x]+=w[y];
    vector<Side> L,R;A a{};sides(L,a,0,6,0,0);sides(R,a,0,5,0,0);
    int B=(L.size()+63)/64;
    vector<U> reach(size_t(S)*B);
    for(int p=0;p<(int)L.size();p++)reach[size_t(L[p].code)*B+p/64]|=U(1)<<(p%64);
    // p vertices already placed. At the next core vertex x, earlier red
    // neighbours <= p-6, and later red neighbours <= 24-p. These bounds
    // depend only on the prefix multiset, not which six vertices started it.
    A red{};int p=0;
    for(int s=0;s<S-1;s++){
        if(p>=6&&p<25){
            U* f=&reach[size_t(s)*B];U alive=0;
            for(int k=0;k<B;k++)alive|=f[k];
            if(alive)for(int x=0;x<n;x++)
                if(a[x]<w[x]&&red[x]<=p-6&&degree[x]-red[x]<=24-p){
                    U* t=f+size_t(step[x])*B;
                    for(int k=0;k<B;k++)t[k]|=f[k];
                }
        }
        for(int x=0;;x++){
            int change=a[x]==w[x]?-w[x]:1;
            a[x]+=change;p+=change;
            for(int m=g[x];m;m&=m-1)red[__builtin_ctz(m)]+=change;
            if(change==1)break;
        }
    }
    long long dis=0,both=0,samples=0;
    for(int j=0;j<(int)R.size();j++){
        auto &r=R[j];int end=S-1-r.code;
        for(int i=0;i<(int)L.size();i++){
            auto &l=L[i];bool ok=true;
            for(int x=0;x<n;x++)if(l.c[x]+r.c[x]>w[x])ok=false;
            dis+=ok;
            U bit=U(1)<<(i%64);
            if(!(reach[size_t(end)*B+i/64]&bit))continue;
            assert(ok);both++;
            if(mix(id*1000003u+i*1009u+j)%383)continue;
            samples++;
            A h{};
            for(int x=0;x<n;x++)h[x]=w[x]-r.c[x];
            vector<int> c;
            int s=end;
            for(int p=24;p>=6;p--){
                int x=0;
                for(;x<n;x++)if(h[x]>l.c[x]&&(reach[size_t(s-step[x])*B+i/64]&bit)){
                    int d=0;for(int m=g[x];m;m&=m-1)d+=h[__builtin_ctz(m)];
                    if(d<=p-6&&degree[x]-d<=24-p)break;
                }
                assert(x<n);c.push_back(x);h[x]--;s-=step[x];
            }
            assert(s==l.code);
            reverse(c.begin(),c.end());
            jobs.push_back({id,n,g,expand(l.c),c,expand(r.c)});
        }
    }
    auto &t=totals[n==11];
    t[0]+=dis;t[1]+=both;t[2]+=samples;t[3]+=(both!=0);
    if(id%30==0)cout<<"DP graph "<<id<<" states "<<S<<" disjoint "<<dis<<" feasible "<<both<<endl;
}
bool match(const Job& h){
    int e[19][19]{},k=0;
    auto blue=[&](int x,int y){return !(h.g[x]>>y&1);};
    for(int i=0;i<19;i++)for(int j=i+1;j<19;j++)
        if(blue(h.c[i],h.c[j]))e[i][j]=++k;
    vector<vector<int>> adj;
    for(int i=0;i<19;i++)for(int s=0;s<2;s++){
        vector<int> v;
        for(int j=0;j<19;j++){
            if(!s&&j<i&&e[j][i])v.push_back(e[j][i]);
            if(s&&j>i&&e[i][j])v.push_back(e[i][j]);
        }
        for(int x:(s?h.r:h.l))if(!blue(x,h.c[i]))adj.push_back(v);
    }
    stable_sort(adj.begin(),adj.end(),[](auto& a,auto& b){return a.size()<b.size();});
    vector<int> mate(k+1,-1),seen(k+1,-1);
    for(int t=0;t<(int)adj.size();t++){
        auto augment=[&](auto&& self,int u)->bool{
            for(int v:adj[u])if(seen[v]!=t){
                seen[v]=t;
                if(mate[v]<0||self(self,mate[v])){mate[v]=u;return true;}
            }
            return false;
        };
        if(!augment(augment,t))return false;
    }
    return true;
}
bool has(const Job& h,const vector<int>& l,const vector<int>& r){
    int v[30],z=0,col[30]{};
    for(int x:l)v[z++]=x;
    for(int x:h.c)v[z++]=x;
    for(int x:r)v[z++]=x;
    for(int i=z-2;i>=0;i--){
        int row=0;
        for(int j=i+1;j<z;j++)if(!(h.g[v[i]]>>v[j]&1)){
            int a=max(2,1+col[j]),b=max(2,1+row);
            if(a>=13)return true;
            row=max(row,a);col[j]=max(col[j],b);
        }
    }
    return false;
}
int perms(const vector<int>& v){
    int f[]={1,1,2,6,24,120,720};
    int a=f[v.size()];
    for(int i=0;i<(int)v.size();){
        int j=i+1;while(j<(int)v.size()&&v[j]==v[i])j++;a/=f[j-i];i=j;
    }
    return a;
}
void certificate(const Job& h,vector<int> l,const vector<int>& r){
    l.insert(l.end(),h.c.begin(),h.c.end());l.insert(l.end(),r.begin(),r.end());
    long long a[30][30]{},b[30][30]{};
    int edges=0,tri=0;
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
        if(h.g[l[i]]>>l[j]&1){
            edges++;
            for(int k=0;k<i;k++)tri+=bool(h.g[l[k]]>>l[i]&1)&&bool(h.g[l[k]]>>l[j]&1);
        }else a[i][j]=b[i][j]=1;
    }
    for(int s=3;s<=13;s++)for(int d=29;d;d--)for(int i=0;i+d<30;i++){
        int j=i+d;if(h.g[l[i]]>>l[j]&1)continue;
        long long u=0,v=0;
        for(int t=i+1;t<j;t++){u+=b[t][j];v+=a[i][t];}
        a[i][j]=u;b[i][j]=v;
    }
    long long count=0;for(auto& row:a)for(auto t:row)count+=t;
    assert(count==0&&tri==0&&edges==171);
    cout<<"WITNESS "<<h.id<<" masks";
    for(int x=0;x<h.n;x++)cout<<" "<<h.g[x];
    cout<<" word ";for(int x:l)cout<<"0123456789A"[x];
    cout<<" red "<<edges<<" triangle "<<tri<<" AP13 "<<count<<endl;exit(0);
}
int main(){
    using C=chrono::steady_clock;
    auto start=C::now();int id=0;
    while(cin>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];graph(id++);
    }
    for(int k=0;k<2;k++){
        cout<<"full DP n="<<(k?11:8)<<" disjoint/feasible/sampled/graphs";
        for(auto t:totals[k])cout<<" "<<t;cout<<endl;
    }
    long long st[2][9]{};
    for(const Job& h:jobs){
        if(chrono::duration<double>(C::now()-start).count()>263)break;
        auto& t=st[h.n==11];t[0]++;
        if(!match(h))continue;
        t[1]++;t[2]+=perms(h.l)*perms(h.r);
        if(has(h,{},{})){t[3]++;continue;}
        bool kill=false;
        for(int x:h.l){
            for(int y:h.r){
                vector<int> l(count(h.l.begin(),h.l.end(),x),x),r(count(h.r.begin(),h.r.end(),y),y);
                if(has(h,l,r)){kill=true;break;}
            }
            if(kill)break;
        }
        if(kill){t[4]++;continue;}
        vector<vector<int>> left,right;
        auto l=h.l,r=h.r;
        do{if(!has(h,l,{}))left.push_back(l);}while(next_permutation(l.begin(),l.end()));
        if(left.empty()){t[5]++;continue;}
        do{if(!has(h,{},r))right.push_back(r);}while(next_permutation(r.begin(),r.end()));
        if(right.empty()){t[6]++;continue;}
        t[7]++;
        for(auto& u:left)for(auto& v:right){t[8]++;if(!has(h,u,v))certificate(h,u,v);}
    }
    for(int k=0;k<2;k++){
        cout<<"fixed-core exterior exhaustion n="<<(k?11:8)
            <<" sampled-processed/matching/words-covered/core-only/uniform-subword/no-left-perm/no-right-perm/joint-jobs/joint-words";
        for(auto t:st[k])cout<<" "<<t;cout<<endl;
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"joint.cpp",Path(d)/"joint"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=281)
```

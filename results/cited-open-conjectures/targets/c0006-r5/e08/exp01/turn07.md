```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
rows = [(g,w) for g,ws in json.loads(zlib.decompress(base64.b85decode(payload))) for w in ws]
inp = ''.join(' '.join(map(str,(i,len(g),*g,*w)))+'\n' for i,(g,w) in enumerate(rows))

# A cut gives a cheap Hall-type obstruction before either side is ordered.
# For ANY a>=7 selected low vertices and b>=6 selected high vertices,
# outer column/row peeling on their cross rectangle permits only
# 6b+5a-30 blue edges. Thus red supply must be >=(a-6)(b-5).
# This includes the label demands across the cut when the selected sets
# contain the six left and five right exterior vertices.
src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,11>;
int id,n,S,full,g[11],w[11],deg[11],stepv[11];
vector<uint16_t> adj;
vector<unsigned char> back,forward,ok,level;
struct Biclique{int left,right;};
vector<Biclique> bc;
int pop(int m){return __builtin_popcount(m);}
int low(int m){return __builtin_ctz(m);}
int wt(int m,const A& a){
    int z=0;while(m){z+=a[low(m)];m&=m-1;}return z;
}
void setup(){
    S=1;full=(1<<n)-1;
    for(int x=0;x<n;x++){
        stepv[x]=S;S*=1+w[x];deg[x]=0;
        for(int m=g[x];m;m&=m-1)deg[x]+=w[low(m)];
    }
    bc.clear();
    auto common=[&](int m){
        int r=full;for(;m;m&=m-1)r&=~g[low(m)];return r;
    };
    A W{};copy(w,w+n,W.begin());
    for(int l=1;l<=full;l++){
        int r=common(l);
        if(r&&common(r)==l&&wt(l,W)>=7&&wt(r,W)>=6)bc.push_back({l,r});
    }
    adj.assign(S,0);back.assign(S,0);forward.assign(S,0);
    ok.assign(S,1);level.assign(S,0);
    A a{},red{};int p=0;
    for(int s=0;s<S;s++){
        level[s]=p;
        for(int x=0;x<n;x++)if(a[x]<w[x]&&red[x]<=max(0,p-6)&&deg[x]-red[x]<=max(0,24-p))
            adj[s]|=1<<x;
        if(s+1<S)for(int x=0;;x++){
            int d=a[x]==w[x]?-w[x]:1;a[x]+=d;p+=d;
            for(int m=g[x];m;m&=m-1)red[low(m)]+=d;
            if(d==1)break;
        }
    }
}
void paths(){
    fill(back.begin(),back.end(),0);fill(forward.begin(),forward.end(),0);
    back.back()=1;
    for(int s=S-2;s>=0;s--)if(ok[s])
        for(int m=adj[s];m;m&=m-1)if(back[s+stepv[low(m)]]){back[s]=1;break;}
    if(!back[0])return;
    forward[0]=1;
    for(int s=0;s<S;s++)if(forward[s])
        for(int m=adj[s];m;m&=m-1){
            int t=s+stepv[low(m)];if(back[t])forward[t]=1;
        }
}
void decode(int s,A& l,A& r){
    for(int x=n-1;x>=0;x--){l[x]=s/stepv[x];s%=stepv[x];r[x]=w[x]-l[x];}
}
bool rectangle(const A& u,const A& v,int um,int lossU,int lossV){
    // For fixed U with |U|>lossU, choose every opposite type giving
    // positive net supply deficit. At a violation one may likewise
    // replace U by whole type classes, since the objective is bilinear.
    for(int m=um;m;m=(m-1)&um){
        int z=wt(m,u)-lossU;
        if(z<=0)continue;
        int surplus=-lossV*z;
        for(int y=0;y<n;y++)if(v[y]){
            surplus+=v[y]*max(0,z-wt(m&g[y],u));
            if(surplus>0)return false;
        }
    }
    return true;
}
long long totals[2][8]{};
void run(){
    setup();paths();assert(back[0]);
    long long t[8]={1,0,0,0,0,0,0,0};
    for(int s=0;s<S;s++)if(forward[s]&&level[s]==15)t[1]++;
    // First remove cut states containing a complete blue 7-by-6.
    for(int s=0;s<S;s++)if(forward[s]&&level[s]>=7&&level[s]<=24){
        A l{},r{};decode(s,l,r);
        for(auto b:bc)if(wt(b.left,l)>=7&&wt(b.right,r)>=6){ok[s]=0;t[2]++;break;}
    }
    paths();
    for(int s=0;s<S;s++)if(forward[s]&&level[s]==15)t[3]++;
    // Midpoint first: if there is no route through it, other cuts are moot.
    for(int phase=0;phase<2&&back[0];phase++){
        for(int s=0;s<S;s++)if(forward[s]&&level[s]>=7&&level[s]<=24&&((level[s]==15)==(phase==0))){
            A l{},r{};decode(s,l,r);int lm=0,rm=0;
            for(int x=0;x<n;x++){if(l[x])lm|=1<<x;if(r[x])rm|=1<<x;}
            bool good=pop(lm)<=pop(rm)?rectangle(l,r,lm,6,5):rectangle(r,l,rm,5,6);
            if(!good){ok[s]=0;t[4]++;}
        }
        paths();
    }
    for(int s=0;s<S;s++)if(forward[s]){
        if(level[s]==15)t[5]++;
        t[6]++;
    }
    t[7]=back[0];
    for(int k=0;k<8;k++)totals[n==11][k]+=t[k];
    if(id%20==0||!t[7]){
        cout<<"graph "<<id<<" midpoint capacities/biclique/all-rectangles "
            <<t[1]<<" "<<t[3]<<" "<<t[5]<<" globally viable states "<<t[6]<<endl;
    }
}
int main(){
    auto start=chrono::steady_clock::now();
    while(cin>>id>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];run();
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>251)break;
    }
    for(int j=0;j<2;j++){
        cout<<"n="<<(j?11:8)<<" graphs/mid-start/biclique-rejected-states/mid-after-biclique/"
              "rectangle-rejected-states/mid-final/viable-states/surviving-graphs";
        for(auto v:totals[j])cout<<" "<<v;cout<<endl;
    }
}
"""
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"cuts.cpp",Path(d)/"cuts"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=277)
```

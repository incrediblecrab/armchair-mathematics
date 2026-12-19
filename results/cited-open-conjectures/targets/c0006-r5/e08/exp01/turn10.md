```python
import base64, json, shutil, subprocess, tempfile, zlib
from itertools import combinations
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
rows = [(g,w) for g,ws in json.loads(zlib.decompress(base64.b85decode(payload))) for w in ws]

def certificate(word, red):
    n=len(word)
    b=[[i<j and not red(word[i],word[j]) for j in range(n)] for i in range(n)]
    l=r=b
    counts={}
    for s in range(3,14):
        l,r=([[sum(r[h][j] for h in range(i+1,j)) if b[i][j] else 0
               for j in range(n)] for i in range(n)],
             [[sum(l[i][h] for h in range(i+1,j)) if b[i][j] else 0
               for j in range(n)] for i in range(n)])
        counts[s]=sum(map(sum,l))
    tri=sum(not (b[i][j] or b[i][k] or b[j][k]) for i,j,k in combinations(range(n),3))
    return n,n*(n-1)//2-sum(map(sum,b)),tri,counts[12],counts[13]

seed="30303030304404444411221122121"
print("control N/red/triangles/AP12/AP13:",
      certificate(seed,lambda x,y: ''.join(sorted((x,y))) in {"02","04","13","14","23"}),flush=True)

# Resume from the first graph whose completion line was truncated.
# This replay does not rely on mixed schedules or the 66-position wedge:
# just the original capacity inequalities, exact prefix APs, complete
# blue biclique extensions, and the single all-inner deletion schedule.
src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,11>;using U=uint32_t;using H=uint64_t;
constexpr int B=WIDTH;
using Bits=array<H,B>;using T=array<Bits,6>;
struct State{int to[11]{},choices=0,blue[11]{};T pre{},suf{};};
int n,id,g[11],w[11],stp[11],deg[11],v[30],maxp;
vector<State> states;
vector<pair<int,int>> bc;
T offers[30];Bits hasType[11];
U pos[11],occ[11],odd[31][7],taken[31][5];
long long visited,reject[4];bool stopped=false;
auto deadline=chrono::steady_clock::now();
int low(U x){return __builtin_ctz(x);}
int wt(int m,const A& a){
    int z=0;for(;m;m&=m-1)z+=a[low(m)];return z;
}
void setup(){
    int S=1,full=(1<<n)-1;
    auto common=[&](int m){
        int r=full;for(;m;m&=m-1)r&=~g[low(m)];return r;
    };
    bc.clear();fill(hasType,hasType+11,Bits{});
    for(int m=1;m<=full;m++)if(common(m)&&common(common(m))==m){
        int k=bc.size();assert(k<64*B);bc.emplace_back(m,common(m));
        for(int a=m;a;a&=a-1)hasType[low(a)][k/64]|=H(1)<<(k%64);
    }
    for(int x=0;x<n;x++){
        stp[x]=S;S*=1+w[x];deg[x]=0;
        for(int m=g[x];m;m&=m-1)deg[x]+=w[low(m)];
    }
    vector<uint16_t> adj(S);vector<char> back(S),front(S);
    A a{},d{},r{};
    auto decode=[&](int s){
        for(int x=n-1;x>=0;x--){a[x]=s/stp[x];s%=stp[x];r[x]=w[x]-a[x];}
    };
    int p=0;
    for(int s=0;s<S;s++){
        for(int x=0;x<n;x++)if(a[x]<w[x]&&d[x]<=max(0,p-6)&&deg[x]-d[x]<=max(0,24-p))
            adj[s]|=1<<x;
        if(s+1<S)for(int x=0;;x++){
            int t=a[x]==w[x]?-w[x]:1;a[x]+=t;p+=t;
            for(int m=g[x];m;m&=m-1)d[low(m)]+=t;
            if(t==1)break;
        }
    }
    back.back()=1;
    for(int s=S-2;s>=0;s--)for(int m=adj[s];m;m&=m-1)if(back[s+stp[low(m)]]){
        back[s]=1;break;
    }
    front[0]=back[0];
    for(int s=0;s<S;s++)if(front[s]){
        decode(s);
        for(auto [l,h]:bc)if(wt(l,a)>=7&&wt(h,r)>=6){front[s]=0;break;}
        if(front[s])for(int m=adj[s];m;m&=m-1){int t=s+stp[low(m)];front[t]|=back[t];}
    }
    vector<int> out(S,-1);states.clear();
    for(int s=S-1;s>=0;s--)if(front[s]){
        State q{};
        for(int m=adj[s];m;m&=m-1){
            int x=low(m),t=out[s+stp[x]];
            if(t>=0){q.to[x]=t;q.choices|=1<<x;}
        }
        if(!q.choices&&s!=S-1)continue;
        decode(s);
        for(int x=0;x<n;x++)q.blue[x]=wt(full&~g[x],r);
        for(int k=0;k<int(bc.size());k++){
            auto [l,h]=bc[k];H bit=H(1)<<(k%64);
            for(int t=1;t<=min(5,wt(l,a));t++)q.pre[t][k/64]|=bit;
            for(int t=1;t<=min(5,wt(h,r));t++)q.suf[t][k/64]|=bit;
        }
        out[s]=states.size();states.push_back(q);
    }
    assert(out[0]==int(states.size())-1);
}
bool pass(int p,int x,U blue,const State& f){
    int j=p+1;
    odd[j][0]=(U(1)<<j)-1;
    for(int t=1;t<=6;t++){
        U z=blue&odd[p][t-1];
        U a=z?blue&((U(1)<<(31-__builtin_clz(z)))-1):0;
        if(t==6&&a){reject[0]++;return false;}
        odd[j][t]=odd[p][t]|a;
        for(U m=a&~odd[p][t];m;m&=m-1){
            int i=low(m),s=6-t;
            for(int b=0;b<B;b++)if(offers[i][s][b]&f.suf[s][b]){
                reject[1]++;return false;
            }
        }
    }
    U z=blue;
    for(int t=0;t<6;t++){
        if(j>2*t+1){
            if(!z){reject[2]++;return false;}
            z^=U(1)<<(31-__builtin_clz(z));
        }else assert(!z);
        if(t<5){taken[j][t]=taken[p][t]|z;z&=taken[p][t];}
    }
    if(z){reject[2]++;return false;}
    if(j>=16)for(int y=0;y<n;y++)if(f.blue[y]<5){
        U m=occ[y]|(x==y?(U(1)<<p):0);
        for(;m;m&=m-1){
            int i=low(m),need=0;
            for(int t=0;t<5&&2*t+2<=29-i;t++)need+=!(taken[j][t]>>i&1);
            if(need>f.blue[y]){reject[3]++;return false;}
        }
    }
    return true;
}
void dfs(int p,int state){
    visited++;maxp=max(maxp,p);
    if(!(visited%65536)&&chrono::steady_clock::now()>deadline){stopped=true;return;}
    if(p==30){
        cout<<"CANDIDATE "<<id<<" ";for(int x:v)cout<<"0123456789A"[x];cout<<endl;exit(0);
    }
    U bit=U(1)<<p;const State& q=states[state];
    for(int m=q.choices;m&&!stopped;m&=m-1){
        int x=low(m),t=q.to[x];U blue=(bit-1)^pos[x];
        if(!pass(p,x,blue,states[t]))continue;
        for(int s=1;s<=5;s++)for(int b=0;b<B;b++)offers[p][s][b]=q.pre[s][b]&hasType[x][b];
        v[p]=x;occ[x]^=bit;
        for(int a=g[x];a;a&=a-1)pos[low(a)]^=bit;
        dfs(p+1,t);
        for(int a=g[x];a;a&=a-1)pos[low(a)]^=bit;
        occ[x]^=bit;
    }
}
int main(){
    deadline=chrono::steady_clock::now()+chrono::seconds(254);
    int completed=0,highest=-1;long long total=0;
    while(cin>>id>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];
        setup();visited=0;maxp=0;fill(reject,reject+4,0);
        if(!states.empty())dfs(0,states.size()-1);
        if(stopped){cout<<"PARTIAL "<<id<<" nodes "<<visited<<endl;break;}
        completed++;highest=id;total+=visited;
        if(id%5==0||id==227)cout<<"exhausted through "<<id<<" local nodes "<<visited
                                <<" deepest prefix "<<maxp<<endl;
    }
    cout<<"completed/last-completed-id/total-complete-nodes "<<completed<<" "<<highest<<" "<<total<<endl;
}
"""
def width(g):
    f=(1<<len(g))-1
    def common(m):
        r=f
        for i,k in enumerate(g):
            if m>>i&1:r&=~k
        return r
    return (sum(bool(common(m)) and common(common(m))==m for m in range(1,f+1))+63)//64
src=src.replace("WIDTH",str(max(width(g) for g in {tuple(g) for g,w in rows})))
inp=''.join(' '.join(map(str,(i,len(g),*g,*w)))+'\n'
            for i,(g,w) in enumerate(rows) if i>=189)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"finish.cpp",Path(d)/"finish"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    result=subprocess.run([str(e)],input=inp,text=True,capture_output=True,check=True,timeout=277)
    print(result.stdout,end="")
    for line in result.stdout.splitlines():
        if line.startswith("CANDIDATE "):
            _,i,word=line.split(); g,w=rows[int(i)]
            z=certificate([int(x,16) for x in word],lambda a,b:g[a]>>b&1)
            assert z[0:3]==(30,171,0) and z[-1]==0
            print("verified word, masks, N/red/triangles/AP12/AP13:",word,g,z)
```

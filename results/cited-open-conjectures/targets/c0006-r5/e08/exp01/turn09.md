```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
rows = [(g,w) for g,ws in json.loads(zlib.decompress(base64.b85decode(payload))) for w in ws]
def bicliques(g):
    full=(1<<len(g))-1
    def common(m):
        r=full
        for i,v in enumerate(g):
            if m>>i&1:r &= ~v
        return r
    return [(m,common(m)) for m in range(1,full+1) if common(m) and common(common(m))==m]
B=max((len(bicliques(g))+63)//64 for g in {tuple(g) for g,w in rows})
skip={0,28,73,147,227}  # already exhausted in turn 6
inp=''.join(' '.join(map(str,(i,len(g),*g,*w)))+'\n' for i,(g,w) in enumerate(rows) if i not in skip)

src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using H=uint64_t;
using Clock=chrono::steady_clock;
constexpr int B=WIDTH;
using Bits=array<H,B>;
using Table=array<Bits,6>;
struct State{int next[11]{},choices=0; Table low{},high{}; int futureBlue[11]{};};
int n,g[11],w[11],stride[11],deg[11],word[30],id;
int child[100][3],parentN[100],op[100],depthN[100],nn,leaves[12],pureRow[5];
U claim[31][100],rest[100],odd[31][7],pos[11],typepos[11],wedge[31];
vector<pair<int,int>> bc;
Bits incl[11];Table offer[30];
vector<State> st;
Clock::time_point deadline;
long long visits,reject[5],expanded;
int deepest;bool timeoutFlag;
int low(U x){return __builtin_ctz(x);}
int weight(int m,const array<int,11>& a){
    int z=0;for(;m;m&=m-1)z+=a[low(m)];return z;
}
void trie(){
    for(int q=0;q<12;q++){
        int node=0,b=0;
        for(int t=0;t<11;t++){
            int k=t==q?2:b++%2;
            if(!child[node][k]){
                int v=++nn;assert(v<100);
                child[node][k]=v;parentN[v]=node;op[v]=k;depthN[v]=t+1;
            }
            node=child[node][k];
            if(q==11&&k==1)pureRow[t/2]=node;
        }
        leaves[q]=node;
    }
}
bool saturation(int j,U blue){
    rest[0]=blue;
    for(int v=1;v<=nn;v++){
        U z=rest[parentN[v]];
        if(op[v]==1){
            U old=claim[j-1][v];claim[j][v]=old|z;z&=old;
        }else if(j>depthN[v]){
            if(!z)return false;
            z^=op[v]==2?(z&-z):(U(1)<<(31-__builtin_clz(z)));
        }
        rest[v]=z;
    }
    for(int v:leaves)if(rest[v])return false;
    return true;
}
bool oddPaths(int j,U blue,const State& next){
    // odd[p][t] marks starts of AP_(2t+1) in the prefix ending at p.
    // The new largest vertex connects an earlier start to an old start.
    const U* old=odd[j-1];U* now=odd[j];now[0]=(U(1)<<j)-1;
    for(int t=1;t<=6;t++){
        U h=blue&old[t-1],more=0;
        if(h)more=blue&((U(1)<<(31-__builtin_clz(h)))-1);
        if(t==6&&more){reject[1]++;return false;}
        now[t]=old[t]|more;
        // A newly obtained inner AP can already force AP13 in EVERY
        // suffix order. Use s earlier lows and s still-unplaced highs
        // of a complete blue biclique. Only its low side must contain
        // the start i; the highs need not form a clique.
        if(t<6){
            int s=6-t;
            for(U m=more&~old[t];m;m&=m-1){
                int i=low(m);
                for(int b=0;b<B;b++)if(offer[i][s][b]&next.high[s][b]){
                    reject[2]++;return false;
                }
            }
        }
    }
    return true;
}
void certificate(){
    long long l[30][30]{},r[30][30]{};
    int red=0,tri=0;
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
        if(g[word[i]]>>word[j]&1){
            red++;
            for(int k=0;k<i;k++)tri+=bool(g[word[k]]>>word[i]&1)&&bool(g[word[k]]>>word[j]&1);
        }else l[i][j]=r[i][j]=1;
    }
    for(int t=3;t<=13;t++)for(int d=29;d;d--)for(int i=0;i+d<30;i++){
        int j=i+d;if(g[word[i]]>>word[j]&1)continue;
        long long a=0,b=0;for(int k=i+1;k<j;k++){a+=r[k][j];b+=l[i][k];}
        l[i][j]=a;r[i][j]=b;
    }
    long long c=0;for(auto& row:l)for(auto x:row)c+=x;
    assert(!c&&!tri&&red==171);
    cout<<"WITNESS graph "<<id<<" word ";for(int x:word)cout<<"0123456789A"[x];
    cout<<" red/triangles/AP13 "<<red<<" "<<tri<<" "<<c<<" masks";
    for(int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;exit(0);
}
void dfs(int p,int index){
    visits++;deepest=max(p,deepest);
    if(p==30){certificate();return;}
    if(!(visits%32768)&&Clock::now()>deadline){timeoutFlag=true;return;}
    const State &q=st[index];
    U bit=U(1)<<p,all=bit-1;
    for(int m=q.choices;m&&!timeoutFlag;m&=m-1){
        int x=low(m),j=p+1;U red=pos[x],blue=all^red;
        if(red&wedge[j]){reject[0]++;continue;}
        const State &f=st[q.next[x]];
        if(!oddPaths(j,blue,f))continue;
        if(!saturation(j,blue)){reject[3]++;continue;}
        bool good=true;
        if(j>=16){
            for(int y=0;y<n&&good;y++)if(f.futureBlue[y]<5){
                int k=f.futureBlue[y];U have=typepos[y]|(x==y?bit:0);
                for(;have;have&=have-1){
                    int i=low(have),need=0;
                    for(int t=0;t<5&&2*t+2<=29-i;t++)need+=!(claim[j][pureRow[t]]>>i&1);
                    if(need>k){good=false;break;}
                }
            }
        }
        if(!good){reject[4]++;continue;}
        for(int s=1;s<=5;s++)for(int b=0;b<B;b++)offer[p][s][b]=q.low[s][b]&incl[x][b];
        word[p]=x;typepos[x]^=bit;
        for(int a=g[x];a;a&=a-1)pos[low(a)]^=bit;
        dfs(j,q.next[x]);
        for(int a=g[x];a;a&=a-1)pos[low(a)]^=bit;
        typepos[x]^=bit;
    }
}
void setup(){
    bc.clear();fill(incl,incl+11,Bits{});
    int full=(1<<n)-1,S=1;
    auto common=[&](int m){
        int z=full;for(;m;m&=m-1)z&=~g[low(m)];return z;
    };
    for(int m=1;m<=full;m++)if(common(m)&&common(common(m))==m){
        int k=bc.size();bc.push_back({m,common(m)});
        for(int y=m;y;y&=y-1)incl[low(y)][k/64]|=H(1)<<(k%64);
    }
    for(int x=0;x<n;x++){
        stride[x]=S;S*=w[x]+1;deg[x]=0;
        for(int m=g[x];m;m&=m-1)deg[x]+=w[low(m)];
    }
    vector<uint16_t> adj(S);
    vector<char> back(S),front(S);array<int,11>a{},d{},r{};
    auto decode=[&](int s){
        for(int x=n-1;x>=0;x--){a[x]=s/stride[x];s%=stride[x];r[x]=w[x]-a[x];}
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
    for(int s=S-2;s>=0;s--)for(int m=adj[s];m;m&=m-1)
        if(back[s+stride[low(m)]]){back[s]=1;break;}
    front[0]=back[0];
    for(int s=0;s<S;s++)if(front[s]){
        decode(s);bool bad=false;
        for(auto [l,h]:bc)if(weight(l,a)>=7&&weight(h,r)>=6){bad=true;break;}
        if(bad){front[s]=0;continue;}
        for(int m=adj[s];m;m&=m-1){int t=s+stride[low(m)];front[t]|=back[t];}
    }
    st.clear();vector<int> out(S,-1);
    for(int s=S-1;s>=0;s--)if(front[s]){
        State q{};
        for(int m=adj[s];m;m&=m-1){
            int x=low(m),t=out[s+stride[x]];
            if(t>=0){q.next[x]=t;q.choices|=1<<x;}
        }
        if(!q.choices&&s!=S-1)continue;
        decode(s);
        for(int x=0;x<n;x++)q.futureBlue[x]=weight(full&~g[x],r);
        for(int k=0;k<(int)bc.size();k++){
            auto [l,h]=bc[k];H bit=H(1)<<(k%64);
            for(int t=1;t<=min(5,weight(l,a));t++)q.low[t][k/64]|=bit;
            for(int t=1;t<=min(5,weight(h,r));t++)q.high[t][k/64]|=bit;
        }
        out[s]=st.size();st.push_back(q);
    }
    assert(out[0]==int(st.size())-1);
}
int main(){
    trie();
    for(int j=1;j<=30;j++)for(int i=1;i<j;i++)
        if(i+j<=13||i+j>=50)wedge[j]|=U(1)<<(i-1);
    deadline=Clock::now()+chrono::seconds(255);
    while(cin>>id>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];
        setup();visits=0;deepest=0;fill(reject,reject+5,0);
        if(!st.empty())dfs(0,st.size()-1);
        cout<<id<<(timeoutFlag?" PARTIAL":" EXHAUSTED")<<" nodes "<<visits<<" depth "<<deepest
            <<" reject wedge/AP/forced-extension/rounds/row";
        for(auto t:reject)cout<<" "<<t;cout<<endl;
        if(timeoutFlag||Clock::now()>deadline)break;
    }
}
""".replace("WIDTH",str(B))
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"bridge.cpp",Path(d)/"bridge"
    p.write_text(src)
    subprocess.run([cc,"-O3","-mpopcnt","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=277)
```

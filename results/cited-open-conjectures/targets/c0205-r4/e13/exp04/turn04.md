```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Classify connectivity as well as heavy criticality, independently of matching.
# On each sheet enumerate all (X,S,Y) with no crossing by an unsigned arc.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;
using W=uint64_t;
constexpr M FULL=(1u<<28)-1, F14=16383, SIG=8191;
M B(int i){return 1u<<i;}
int ix(M x){return __builtin_ctz(x);}
int pc(M x){return __builtin_popcount(x);}
const M seed[]={356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560};
struct Edge{int u,v;};
struct Swap{int u,v,x,y;};
struct Sig{M u,v;int flags;};
using Cuts=array<vector<Sig>,4>;
vector<Edge> h;
W low[64][64],states[27][128];
vector<Swap> switches(int lo){
    vector<Swap> out;
    for(int u=lo;u<lo+7;u++)for(int x=u+1;x<lo+7;x++)
    for(int v=lo;v<lo+7;v++)for(int y=lo;y<lo+7;y++)
        if((seed[u]&B(v))&&(seed[x]&B(y))&&u!=y&&x!=v&&v!=y&&
           !(seed[u]&B(y))&&!(seed[x]&B(v)))out.push_back({u,v,x,y});
    return out;
}
Cuts sheet(Swap sw){
    M a[14],un[16384]{};
    copy(seed,seed+14,a);
    for(auto e:h)a[e.u]^=B(e.v);
    a[sw.u]^=B(sw.v)|B(sw.y);a[sw.x]^=B(sw.y)|B(sw.v);
    array<unsigned char,65536> cost;cost.fill(4);
    for(M X=0;X<=F14;X++){
        if(X)un[X]=un[X&(X-1)]|a[ix(X)];
        M bd=un[X]&~X,rest=F14&~(X|bd);
        int d=pc(bd);
        if(d>3)continue;
        auto record=[&](M extra,int n){
            M Y=rest^extra;
            int key=(X>>7)|((Y&127)<<7)|((X!=0)<<14)|((Y!=0)<<15);
            cost[key]=min<int>(cost[key],d+n);
        };
        record(0,0);
        if(d<3)for(M z=rest;z;z&=z-1){
            M i=z&-z;record(i,1);
            if(d<2)for(M w=z^i;w;w&=w-1){
                M j=w&-w;record(i|j,2);
                if(d<1)for(M b=w^j;b;b&=b-1)record(i|j|(b&-b),3);
            }
        }
    }
    Cuts out;
    for(int k=0;k<65536;k++)if(cost[k]<4){
        M u=0,v=0;
        for(int j=0;j<13;j++){
            if(k&B(h[j].u-7))u|=B(j);
            if(k&B(7+h[j].v))v|=B(j);
        }
        out[cost[k]].push_back({u,v,k>>14});
    }
    return out;
}
void cube(int id,M mask,M ones){
    assert(!(ones&~mask));
    W bits=low[mask&63][ones&63];
    int free=(SIG^mask)>>6,at=ones>>6;
    for(int sub=free;;sub=(sub-1)&free){
        states[id][at|sub]|=bits;
        if(!sub)break;
    }
}
void mergeCuts(Sig a,Sig b){
    if((a.flags|b.flags)!=3)return;
    M straight[2]={a.u&a.v,b.u&b.v},cross[2]={a.u&b.v,b.u&a.v};
    M force1=straight[0]|straight[1],force0=cross[0]|cross[1];
    M conflict=force1&force0,mask=force1|force0;
    if(conflict&(conflict-1))return;
    if(!conflict)cube(26,mask,force1);
    for(int sh=0;sh<2;sh++){
        M eligible=conflict?conflict:SIG;
        for(M z=eligible&straight[sh]&~straight[sh^1];z;z&=z-1)
            cube(2*ix(z)+sh,mask,force1&~(z&-z));
        for(M z=eligible&cross[sh]&~cross[sh^1];z;z&=z-1)
            cube(2*ix(z)+sh,mask,force1|(z&-z));
    }
}
struct G{M a[28]{},t[28]{};};
G build(Swap p,Swap q,int s){
    G g;
    for(int sh=0;sh<2;sh++)for(int i=0;i<14;i++){
        M m=seed[i];
        if(sh==0&&i==p.u)m^=B(p.v)|B(p.y);
        if(sh==0&&i==p.x)m^=B(p.v)|B(p.y);
        if(sh==1&&i==q.u)m^=B(q.v)|B(q.y);
        if(sh==1&&i==q.x)m^=B(q.v)|B(q.y);
        for(;m;m&=m-1){
            int j=ix(m),other=sh;
            for(int e=0;e<13;e++)if(i==h[e].u&&j==h[e].v)other^=(s>>e)&1;
            int u=i+14*sh,v=j+14*other;
            assert(u!=v&&!(g.a[u]&B(v)));g.a[u]|=B(v);g.t[v]|=B(u);
        }
    }
    return g;
}
M flood(const M *a,M live){
    M front=live&-live,seen=front;
    while(front){
        M more=0;
        for(;front;front&=front-1)more|=a[ix(front)];
        front=more&live&~seen;seen|=front;
    }
    return seen;
}
int main(){
    for(int i=7;i<14;i++)for(int j=0;j<7;j++)if(seed[i]&B(j))h.push_back({i,j});
    assert(h.size()==13);
    for(int m=0;m<64;m++)for(int v=0;v<64;v++)low[m][m&v]|=W(1)<<v;
    auto ps=switches(0),qs=switches(7);
    vector<Cuts> left,right;
    for(auto p:ps)left.push_back(sheet(p));
    for(auto q:qs)right.push_back(sheet(q));
    long long hist[2][27]{},joint=0;
    int best=-1,bp=-1,bq=-1,bs=-1;
    for(int pi=0;pi<(int)ps.size();pi++)for(int qi=0;qi<(int)qs.size();qi++){
        for(auto &row:states)fill(row,row+128,0);
        for(int i=0;i<=3;i++)for(int j=0;i+j<=3;j++)
            for(auto a:left[pi][i])for(auto b:right[qi][j])mergeCuts(a,b);
        for(int s=0;s<8192;s++){
            W bit=W(1)<<(s&63);
            bool strong=!(states[26][s>>6]&bit);
            int score=0;
            for(int k=0;k<26;k++)score+=(states[k][s>>6]&bit)!=0;
            ++hist[strong][score];
            if(strong&&score>best){best=score;bp=pi;bq=qi;bs=s;}
            joint+=(strong&&score==26);
        }
    }
    const long long expected[]={7395754,406052,726664,28422,1452255,51010,2122130,37754,
                                1956242,0,748845,0,221880};
    for(int k=0;k<=26;k++)assert(hist[0][k]+hist[1][k]==(k<=12?expected[k]:0));
    for(int b=0;b<=1;b++){
        printf("Strongly 4-connected=%d. Score:count",b);
        long long sum=0;
        for(int k=0;k<=26;k++)if(hist[b][k]){
            printf(" %d:%lld",k,hist[b][k]);sum+=hist[b][k];
        }
        printf("; total %lld\n",sum);
    }
    printf("Joint counterexamples %lld\n",joint);
    assert(best>=0);
    auto p=ps[bp],q=qs[bq];
    printf("First strongly 4-connected maximum %d: P (%d,%d;%d,%d), Q (%d,%d;%d,%d), s=%d\n",
           best,p.u,p.v,p.x,p.y,q.u,q.v,q.x,q.y,bs);
    G g=build(p,q,bs);
    printf("Loopless outgoing masks:");for(M z:g.a)printf(" %u",z);puts("");
    vector<M> del{0};
    for(int a=0;a<28;a++){
        del.push_back(B(a));
        for(int b=0;b<a;b++){
            del.push_back(B(a)|B(b));
            for(int c=0;c<b;c++)del.push_back(B(a)|B(b)|B(c));
        }
    }
    assert(del.size()==3683);
    int critical=0,heavyCritical=0,arcs=0;
    for(M S:del){M live=FULL^S;assert(flood(g.a,live)==live&&flood(g.t,live)==live);}
    for(int r=0;r<28;r++){
        assert((pc(g.a[r])==4&&pc(g.t[r])==5)||(pc(g.a[r])==5&&pc(g.t[r])==4));
        for(M z=g.a[r];z;z&=z-1){
            int c=ix(z);g.a[r]^=B(c);g.t[c]^=B(r);++arcs;
            bool failed=false;
            for(M S:del){
                M live=FULL^S;
                if(flood(g.a,live)!=live||flood(g.t,live)!=live){failed=true;break;}
            }
            critical+=failed;heavyCritical+=failed&&r%14>=7&&c%14<7;
            g.a[r]|=B(c);g.t[c]|=B(r);
        }
    }
    assert(heavyCritical==best&&arcs==126&&critical==100+best);
    printf("Direct replay: 3683/3683 deletion sets passed; critical %d/%d, heavy critical %d/26\n",
           critical,arcs,heavyCritical);
}
'''
with TemporaryDirectory() as td:
    d = Path(td)
    (d / "cuts.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", str(d/"cuts.cpp"),
                    "-o", str(d/"cuts")], check=True)
    subprocess.run([str(d/"cuts")], check=True, timeout=278)
```

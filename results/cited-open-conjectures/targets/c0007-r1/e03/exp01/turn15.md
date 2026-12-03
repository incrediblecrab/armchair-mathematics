```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
import tempfile, subprocess, shutil

# Exact projection of case a=19, simultaneously for every tight prefix
# from turn 14. H has six vertices, all blue to 25. Its red graph has
# a matching of size two: otherwise its edges are a star or triangle;
# a star leaves a blue K5, and a red triangle is impossible since it
# has >=14-3 common red neighbours among the AP4 starts of P.
#
# First find every possible ordered red pair of columns over P. Then
# try to append two disjoint such pairs, in all three possible orders
# of their four endpoints. Test all 16 colourings of the four other
# suffix edges. Include 25 throughout the final direct test.
r=int("14c73980e61ae0879",16)
P12=tuple(C(range(12),2))
R=[0]*12
for k,(i,j) in enumerate(P12):
    if r>>k&1:R[i]|=1<<j;R[j]|=1<<i
tw=[sum(1<<j for j in range(i) if not ((R[i]^R[j])&~((1<<i)|(1<<j))))
    for i in range(12)]
cores=set()
def orders(o,rem,pred,S,T):
    if not rem:
        cores.add(tuple(sum(1<<j for j in range(12) if j!=i and not
                            (R[o[i]]>>o[j]&1)) for i in range(12)))
        return
    q=rem
    while q:
        bit=q&-q;q^=bit;v=bit.bit_length()-1
        if tw[v]&rem:continue
        b=pred[v]
        if (b&(b-1))&T:continue
        hit=S&b
        nt=T|(b&((1<<(hit.bit_length()-1))-1)) if hit else T
        pp=pred.copy()
        for u in range(12):
            if rem>>u&1 and u!=v and not(R[v]>>u&1):pp[u]|=1<<len(o)
        orders(o+(v,),rem^bit,pp,S|b,nt)
orders((),4095,[0]*12,0,0)
inputs=[]
for A in sorted(cores):
    for q in C(range(12),5):
        if not all(A[i]>>j&1 for i,j in C(q,2)):continue
        rest=4095^sum(1<<i for i in q)
        x=rest
        while x:
            y=rest^x
            if x<y and 2<=x.bit_count()<=5:
                inputs.append((*A,x,y))
            x=(x-1)&rest
assert len(cores)==30 and len(inputs)==6720

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P=array<int,18>;
constexpr int M=(1<<18)-1;
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int low(int x){return x&-x;}
int belowHi(int x){return x?((1<<(31-__builtin_clz((unsigned)x)))-1):0;}
int A[18],ordr[18];set<P> catalog;
void build(int n,int core,int twins,int rem,int S,int T,P pred){
    if(pc(T)>14)return;
    if(!rem){
        P a{};
        for(int i=0;i<18;i++)for(int j=0;j<18;j++)
            if(A[ordr[i]]>>ordr[j]&1)a[i]|=1<<j;
        catalog.insert(a);return;
    }
    int choices=((core<12)?1<<core:0)|((twins<4)?1<<(14+twins):0)|(3<<12);
    for(int q=rem;q;q&=q-1){
        int b=pred[ix(q)];
        if((b&(b-1))&T)return;
    }
    for(int q=rem&choices;q;q&=q-1){
        int v=ix(q),b=pred[v],rest=rem^(1<<v);
        P p=pred;
        for(int w=rest&A[v];w;w&=w-1)p[ix(w)]|=1<<n;
        ordr[n]=v;
        build(n+1,core+(v<12),twins+(v>=14),rest,S|b,T|(b&belowHi(b&S)),p);
    }
}
bool step(int b,int& S,int& T){
    if((b&(b-1))&T)return false;
    T|=b&belowHi(b&S);S|=b;return true;
}
bool triangle(const P& red,int u){
    for(int q=u;q;q&=q-1){
        int j=ix(q);
        for(int w=red[j]&q;w;w&=w-1)if(red[ix(w)]&red[j]&q)return true;
    }
    return false;
}
bool redEdge(const P& red,int u){
    for(int q=u;q;q&=q-1)if(red[ix(q)]&u)return true;
    return false;
}
struct Col{int b,s,t;};
using Pair=array<int,2>;
int pattern[3][4]={{0,1,2,3},{0,2,1,3},{0,2,3,1}};
long long leaves=0;
chrono::steady_clock::time_point endTime;
int matching(const P& red,int S,int T,const vector<Pair>& good){
    // If even the required edges alone force an AP6, no choice of
    // colours on the remaining edges rescues it.
    for(const Pair& a:good)for(const Pair& b:good)for(auto &p:pattern){
        if(((++leaves)&16383)==0 && chrono::steady_clock::now()>endTime)return -1;
        int all[4]={a[0],a[1],b[0],b[1]},col[4];
        int s=S,t=T;bool ok=true;
        for(int i=0;i<4;i++){col[i]=all[p[i]];if(!step(col[i],s,t)){ok=false;break;}}
        if(!ok)continue;
        int x[4],y[4],l=0;
        for(int j=1;j<4;j++)for(int i=0;i<j;i++)
            if((p[i]/2)!=(p[j]/2)){x[l]=i;y[l++]=j;}
        for(int mask=0;mask<16;mask++){
            int h[4]={};
            for(int k=0;k<4;k++)if(mask>>k&1){
                h[x[k]]|=1<<y[k];h[y[k]]|=1<<x[k];
            }
            s=S;t=T;ok=true;
            for(int j=0;j<4;j++){
                if(!step(col[j]|((h[j]&((1<<j)-1))<<18),s,t)){ok=false;break;}
            }
            if(!ok || !step(15<<18,s,t))continue;
            // P has no red K4. For every red suffix clique of size
            // 2,3,4, test its exact common red neighbourhood in P.
            for(int sub=1;sub<16 && ok;sub++){
                if(pc(sub)<2)continue;
                int u=M;bool rc=true;
                for(int q=sub;q;q&=q-1){
                    int j=ix(q);if(h[j]&sub){rc=false;break;}
                    u&=~col[j];
                }
                if(!rc)continue;
                if(pc(sub)==2?triangle(red,u):pc(sub)==3?redEdge(red,u):u!=0)ok=false;
            }
            if(ok)return 1;
        }
    }
    return 0;
}
int main(){
    int N;cin>>N;
    for(int k=0;k<N;k++){
        for(int i=0;i<12;i++)cin>>A[i];
        int x,y;cin>>x>>y;
        for(int i=12;i<18;i++){
            A[i]=(63<<12)^(1<<i);
            if(i==12)A[i]=(A[i]^(1<<13))|x;
            if(i==13)A[i]=(A[i]^(1<<12))|y;
        }
        for(int i=0;i<12;i++){
            if(x>>i&1)A[i]|=1<<12;
            if(y>>i&1)A[i]|=1<<13;
        }
        build(0,0,0,M,0,0,P{});
    }
    cout<<"distinct tight ordered prefixes "<<catalog.size()<<endl;
    if(catalog.size()!=14820)return 2;
    int noPair=0,noMatching=0,survive=0,unknown=0;
    map<int,int> pairHist;
    vector<int> example;
    auto start=chrono::steady_clock::now();
    for(const P& p:catalog){
        P red;int S=0,T=0;
        for(int j=0;j<18;j++){
            red[j]=M^p[j]^(1<<j);
            if(!step(p[j]&((1<<j)-1),S,T))return 3;
        }
        if(pc(T)!=14)return 4;
        // A red pair must hit distinct starts i,j. Its 12 other
        // starts exhaust its common red neighbourhood (a 13th
        // would force a red triangle). Thus its masks cover all
        // four nonstarts, and T\{i,j} is red-triangle-free.
        int W=M^T;vector<Col> cs[18];vector<Pair> good;
        for(int q=T;q;q&=q-1){
            int i=ix(q),bit=1<<i;
            for(int w=W;;w=(w-1)&W){
                int b=w|bit,s=S,t=T;
                if(step(b,s,t))cs[i].push_back({b,s,t});
                if(!w)break;
            }
        }
        for(int q=T;q;q&=q-1)for(int w=T^low(q);w;w&=w-1){
            int i=ix(q),j=ix(w);
            if(triangle(red,T^(1<<i)^(1<<j)))continue;
            for(Col x:cs[i])for(Col y:cs[j]){
                if((W&~(x.b|y.b))!=0)continue;
                int s=x.s,t=x.t;
                if(step(y.b,s,t))good.push_back({x.b,y.b});
            }
        }
        pairHist[good.size()]++;
        if(good.empty()){noPair++;continue;}
        double spent=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        if(spent>192){unknown++;continue;}
        endTime=chrono::steady_clock::now()+chrono::milliseconds(80);
        int m=matching(red,S,T,good);
        if(m<0)unknown++;
        else if(m==0)noMatching++;
        else{
            survive++;
            if(example.empty())example.assign(p.begin(),p.end());
        }
    }
    cout<<"prefix partition: no ordered red pair "<<noPair
        <<"; pair but no ordered red matching "<<noMatching
        <<"; matching projection SAT "<<survive<<"; matching unknown "<<unknown<<endl;
    cout<<"ordered-pair count histogram:";
    for(auto h:pairHist)cout<<" "<<h.first<<":"<<h.second;
    cout<<endl<<"first surviving prefix (blue adjacency):";
    for(int x:example)cout<<" "<<x;cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/"t.cc").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(d/"t.cc"),"-o",str(d/"t")],check=True)
    data=str(len(inputs))+"\n"+"\n".join(" ".join(map(str,row)) for row in inputs)+"\n"
    subprocess.run([str(d/"t")],input=data,text=True,check=True)
```

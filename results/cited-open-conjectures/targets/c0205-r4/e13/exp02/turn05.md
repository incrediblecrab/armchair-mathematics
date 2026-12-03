```python
from itertools import combinations_with_replacement
from pathlib import Path
import networkx as nx
import shutil, subprocess, tempfile

# Count relative light placements on the 31 unrestricted join survivors.
# For each individual cut, test exact internal degree feasibility on both sides.
ids = {199,203,204,224,231,233,236,239,240,241,268,270,271,272,273,275,
       303,309,310,311,318,329,331,332,333,337,344,345,346,347,351}
def rooted(T,P,v,parent):
    return ("p" if v in P else "q")+"("+''.join(sorted(
        rooted(T,P,w,v) for w in T[v] if w!=parent))+")"
trees=[(1,0,()),(0,1,())]; seen=set()
for m in range(2,10):
    for T in nx.nonisomorphic_trees(m):
        if m+sum(d==1 for _,d in T.degree())>11: continue
        col=nx.bipartite.color(T)
        for s in (0,1):
            P=sorted(v for v in T if col[v]==s);Q=sorted(set(T)-set(P))
            if max(len(P),len(Q))>5: continue
            key=min(rooted(T,set(P),v,None) for v in T)
            if key not in seen:
                seen.add(key)
                trees.append((len(P),len(Q),tuple((i,j) for i,x in enumerate(P)
                             for j,y in enumerate(Q) if T.has_edge(x,y))))
trees.sort(); data=[]; fid=-1
for f in combinations_with_replacement(range(len(trees)),3):
    if sum(trees[i][0] for i in f)!=7 or sum(trees[i][1] for i in f)!=8: continue
    fid+=1
    if fid not in ids: continue
    a,b,E=0,7,[]
    for i in f:
        ap,bq,L=trees[i]
        E.extend((b+y,a+x) for x,y in L)
        a+=ap;b+=bq
    data.append(' '.join(map(str,[fid]+[z for e in E for z in e])))
assert fid==353 and len(data)==31

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int F=32767,P=127,Q=32640,H=12;
using U=uint64_t;
using Bits=array<U,512>;
int pc[F+1],u[H],v[H],deg[15],pr[7],su[8],ix[15][7];
vector<int> inc[15];
struct Cut{uint16_t x,y;};
vector<Cut> D[H],K[H];
vector<char> memo[H][2];
void bit(Bits& b,int i){b[i>>6]|=1ULL<<(i&63);}
bool get(const Bits& b,int i){return (b[i>>6]>>(i&63))&1;}
void up(Bits& a){
    for(auto &b:a){
        b|=(b&0x5555555555555555ULL)<<1;b|=(b&0x3333333333333333ULL)<<2;
        b|=(b&0x0f0f0f0f0f0f0f0fULL)<<4;b|=(b&0x00ff00ff00ff00ffULL)<<8;
        b|=(b&0x0000ffff0000ffffULL)<<16;b|=b<<32;
    }
    for(int k=1;k<512;k*=2)for(int b=0;b<512;b+=2*k)
        for(int j=0;j<k;j++)a[b+k+j]|=a[b+j];
}
vector<int> mins(Bits a){
    Bits c=a;up(c);vector<int> r;
    for(int j=0;j<512;j++)for(U s=a[j];s;s&=s-1){
        int b=64*j+__builtin_ctzll(s);bool good=true;
        for(int t=b;t;t&=t-1)if(get(c,b^(t&-t))){good=false;break;}
        if(good)r.push_back(b);
    }
    return r;
}
int shore(int z,Cut c){return z<7?c.x:c.y;}
const vector<char>& message(int z,int parent){
    auto &ans=memo[parent][z>=7];if(!ans.empty())return ans;
    vector<vector<int>> lists;
    for(int i:inc[z])if(i!=parent){
        auto &ok=message(z^u[i]^v[i],i);Bits a{};
        for(int j=0;j<(int)ok.size();j++)if(ok[j])bit(a,shore(z,D[i][j]));
        lists.push_back(mins(a));
    }
    int need=max(0,4-deg[z]),avail=(z<7?P:Q)^(1<<z);
    if(need){
        vector<int> L;for(int b=avail;b;b=(b-1)&avail)if(pc[b]==need)L.push_back(b);
        lists.push_back(move(L));
    }
    sort(lists.begin(),lists.end(),[](auto& a,auto& b){return a.size()<b.size();});
    vector<int> unions={0};
    for(auto& L:lists){
        Bits a{};for(int b:unions)for(int t:L)if(!(b&t))bit(a,b|t);
        unions=mins(a);
    }
    Bits a{};for(int b:unions)bit(a,b);up(a);
    for(auto c:D[parent])ans.push_back(get(a,F^shore(z,c)));
    return ans;
}
void domains(){
    fill(deg,deg+15,0);fill(pr,pr+7,0);fill(su,su+8,0);
    for(auto& t:inc)t.clear();
    int lo[H],hi[H];
    for(int i=0;i<H;i++){
        D[i].clear();K[i].clear();memo[i][0].clear();memo[i][1].clear();
        int a=u[i],b=v[i];deg[a]++;deg[b]++;pr[b]|=1<<a;su[a-7]|=1<<b;
        inc[a].push_back(i);inc[b].push_back(i);ix[a][b]=i;
    }
    for(int i=0;i<H;i++){lo[i]=2+(deg[u[i]]==1);hi[i]=11-(deg[v[i]]==1);}
    for(bool change=true;change;){
        change=false;
        for(int z=0;z<15;z++){
            int cap=14-max(0,4-deg[z]);
            for(int i:inc[z])cap-=z<7?lo[i]:13-hi[i];
            assert(cap>=0);
            for(int i:inc[z]){
                if(z<7&&lo[i]+cap<hi[i]){hi[i]=lo[i]+cap;change=true;}
                if(z>=7&&hi[i]-cap>lo[i]){lo[i]=hi[i]-cap;change=true;}
            }
        }
    }
    int nb[256]={},db[256]={},pn[128]={},dr[256]={},dc[128]={},mr[256]={},mc[128]={};
    for(int b=1;b<256;b++){
        int r=b&(b-1),t=__builtin_ctz(b),d=max(0,4-deg[7+t]);
        nb[b]=nb[r]|su[t];db[b]=db[r]|(nb[r]&su[t]);dr[b]=dr[r]+d;mr[b]=max(mr[r],d);
    }
    for(int b=1;b<128;b++){
        int r=b&(b-1),t=__builtin_ctz(b),d=max(0,4-deg[t]);
        pn[b]=pn[r]|pr[t];dc[b]=dc[r]+d;mc[b]=max(mc[r],d);
    }
    for(int s=0;s<=F;s++)if(pc[s]==2){
        int rem=F^s,sp=pc[s&P],sq=2-sp;
        for(int x=(rem-1)&rem;x;x=(x-1)&rem){
            int y=rem^x,b=x>>7,c=y&P,hit=nb[b]&c;
            if(pc[hit]!=1||(hit&db[b]))continue;
            int t=__builtin_ctz(hit),a=__builtin_ctz(pr[t]&x),i=ix[a][t];
            if(pc[x]<lo[i]||pc[x]>hi[i]||pc[nb[b]]+sq<3||pc[pn[c]]+sp<3)continue;
            int w=x&P,z=y>>7,qa=8-pc[z],pa=7-pc[w],lw=3-sp,lz=3-sq;
            if(mr[b]>=qa||mc[c]>=pa||dr[b]>3*qa||dc[c]>3*pa)continue;
            int rd=pc[w]*max(0,4-(7-pc[c])),cd=pc[z]*max(0,4-(8-pc[b]));
            if(rd+cd>4)continue;
            if(w&&z&&(rd>lw||cd>lz||qa<lw||pa<lz||dr[b]>3*qa-lw||dc[c]>3*pa-lz))continue;
            D[i].push_back({(uint16_t)x,(uint16_t)y});
        }
    }
    for(int i=0;i<H;i++){
        auto &a=message(u[i],i),&b=message(v[i],i);
        for(int j=0;j<(int)a.size();j++)if(a[j]&&b[j])K[i].push_back(D[i][j]);
        assert(!K[i].empty());
    }
}

struct Margin{
    int n,M;vector<unsigned char> cap,mx;vector<signed char> cache;
    array<vector<U>,H> mask;
    Margin(int n_,int key):n(n_),M(1<<n),cap(M*M),mx(M),cache(M*M,-1){
        int R[8];
        for(int i=0;i<n;i++)R[i]=3-((key>>i)&1)-((key>>(8+i))&1);
        for(int a=1;a<M;a++){
            int i=__builtin_ctz(a),r=a&(a-1);mx[a]=max<int>(mx[r],R[i]);
            for(int t=0;t<M;t++)
                cap[a*M+t]=cap[r*M+t]+min(R[i],pc[t&~(1<<i)]);
        }
    }
    // A rows exclude C columns; all rows exclude their own diagonal.
    // Saturate column lower demands using row capacities, then fill rows.
    bool feasible(int a,int c,const vector<int>& demand,const vector<int>& subsets){
        auto& val=cache[a*M+c];if(val>=0)return val;
        if(a&&mx[a]>n-1-pc[c])return val=0;
        for(int t:subsets)
            if(cap[((M-1)^a)*M+t]+cap[a*M+(t&~c)]<demand[t])return val=0;
        return val=1;
    }
};
struct Sig{unsigned char in[256]{},cnt[16]{};int margin;};
struct Side{
    int n,M;map<int,int> mk,sk;vector<Margin> margins;vector<Sig> sig;
    Side(int n):n(n),M(1<<n){}
    int signature(array<int,4> a){
        int key=0,one=0,two=0;
        for(int j:a){key=key*8+j;two|=one&(1<<j);one|=1<<j;}
        auto it=sk.find(key);if(it!=sk.end())return it->second;
        int k=one|(two<<8);auto mi=mk.find(k);
        if(mi==mk.end()){
            mi=mk.emplace(k,margins.size()).first;margins.emplace_back(n,k);
        }
        int id=sig.size();sk[key]=id;Sig s{};s.margin=mi->second;
        for(int b=0;b<M;b++)for(int j=0;j<4;j++)if(b&(1<<a[j]))s.in[b]|=1<<j;
        for(int b=0;b<16;b++){
            int m=0;for(int j=0;j<4;j++)if(b&(1<<j))m|=1<<a[j];s.cnt[b]=pc[m];
        }
        sig.push_back(s);return id;
    }
    void prepare(bool rev){
        vector<int> demand(M),sets;int pos=0;
        for(int i=0;i<n;i++)if(deg[(rev?7:0)+i]<4)pos|=1<<i;
        for(int t=1;t<M;t++){
            demand[t]=demand[t&(t-1)]+max(0,4-deg[(rev?7:0)+__builtin_ctz(t)]);
            if((t&pos)==t)sets.push_back(t);
        }
        sort(sets.begin(),sets.end(),[&](int a,int b){return demand[a]>demand[b];});
        for(auto& m:margins){
            fill(m.cache.begin(),m.cache.end(),-1);
            for(int i=0;i<H;i++){
                auto& b=m.mask[i];b.assign((K[i].size()+63)/64,0);
                for(int j=0;j<(int)K[i].size();j++){
                    auto c=K[i][j];
                    if(m.feasible(rev?c.y>>7:c.x&P,rev?c.x>>7:c.y&P,demand,sets))
                        b[j>>6]|=1ULL<<(j&63);
                }
            }
        }
    }
};
struct Lgt{int a,b,s;};
Side L(7),R(8);map<pair<int,int>,vector<Lgt>> groups;
array<int,4> nshape{};
void lights(){
    for(int i=0;i<56;i++)for(int j=i+1;j<56;j++)for(int k=j+1;k<56;k++)for(int m=k+1;m<56;m++){
        array<int,4> e{i,j,k,m},a{},b{};
        int r=0,c=0,rr=0,cc=0;
        for(int t=0;t<4;t++){
            a[t]=e[t]/8;b[t]=e[t]%8;rr|=r&(1<<a[t]);cc|=c&(1<<b[t]);
            r|=1<<a[t];c|=1<<b[t];
        }
        int s=-1;
        if(pc[r]==4&&pc[c]==4)s=3;
        if(pc[r]==3&&pc[c]==4)s=1;
        if(pc[r]==4&&pc[c]==3)s=2;
        if(pc[r]==3&&pc[c]==3)for(int t=0;t<4;t++)
            if((rr&(1<<a[t]))&&(cc&(1<<b[t])))s=0;
        if(s<0)continue;
        int x=L.signature(a),y=R.signature(b);nshape[s]++;
        groups[{L.sig[x].margin,R.sig[y].margin}].push_back({x,y,s});
    }
}
int main(){
    for(int i=1;i<=F;i++)pc[i]=pc[i&(i-1)]+1;
    lights();
    cout<<"shape order: path, tail-fork, head-fork, matching; placements per forest:";
    for(int t:nshape)cout<<" "<<t;cout<<endl;
    array<long long,4> totalFlow{},totalLight{};int id;
    while(cin>>id){
        for(int i=0;i<H;i++)cin>>u[i]>>v[i];
        domains();L.prepare(false);R.prepare(true);
        array<int,H> ord;for(int i=0;i<H;i++)ord[i]=i;
        sort(ord.begin(),ord.end(),[](int a,int b){return K[a].size()<K[b].size();});
        array<int,4> flow{},live{};
        for(auto& [key,ls]:groups){
            auto& m=L.margins[key.first];auto& n=R.margins[key.second];
            array<vector<int>,H> options;bool ok=true;
            for(int i:ord){
                auto &a=m.mask[i],&b=n.mask[i];
                bool any=false;for(int t=0;t<(int)a.size();t++)if(a[t]&b[t]){any=true;break;}
                if(!any){ok=false;break;}
            }
            if(!ok)continue;
            for(int i:ord){
                auto &a=m.mask[i],&b=n.mask[i];
                for(int t=0;t<(int)a.size();t++)for(U z=a[t]&b[t];z;z&=z-1)
                    options[i].push_back(64*t+__builtin_ctzll(z));
            }
            auto seq=ord;sort(seq.begin(),seq.end(),[&](int a,int b){return options[a].size()<options[b].size();});
            for(auto l:ls){
                flow[l.s]++;bool good=true;auto &a=L.sig[l.a],&b=R.sig[l.b];
                for(int i:seq){
                    bool found=false;
                    for(int t:options[i]){
                        auto c=K[i][t];int w=c.x&P,z=c.y>>7,sp=7-pc[w]-pc[c.y&P];
                        int wm=a.in[w],zm=b.in[z];
                        if((wm&zm)||(w&&b.cnt[wm]<3-sp)||(z&&a.cnt[zm]<1+sp))continue;
                        found=true;break;
                    }
                    if(!found){good=false;break;}
                }
                live[l.s]+=good;
            }
        }
        cout<<id<<" margin-flow:";for(int s=0;s<4;s++){cout<<" "<<flow[s];totalFlow[s]+=flow[s];}
        cout<<" light-compatible:";for(int s=0;s<4;s++){cout<<" "<<live[s];totalLight[s]+=live[s];}
        cout<<endl;
    }
    cout<<"TOTAL margin-flow:";for(auto x:totalFlow)cout<<" "<<x;
    cout<<" light-compatible:";for(auto x:totalLight)cout<<" "<<x;cout<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="light-hall-") as tmp:
    w=Path(tmp);(w/"count.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","count.cpp","-o","count"],
                   cwd=w,check=True)
    subprocess.run(["./count"],cwd=w,input="\n".join(data),text=True,check=True)
```

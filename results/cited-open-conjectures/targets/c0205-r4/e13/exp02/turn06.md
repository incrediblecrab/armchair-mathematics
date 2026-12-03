```python
from itertools import combinations_with_replacement
from pathlib import Path
import networkx as nx
import shutil, subprocess, tempfile

# Independently finish the 2,218 individually compatible matchings without SAT.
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
    if fid not in (337,344,351): continue
    a,b,E=0,7,[]
    for i in f:
        ap,bq,L=trees[i]
        E.extend((b+y,a+x) for x,y in L)
        a+=ap;b+=bq
    print("forest",fid,E,flush=True)
    data.append(' '.join(map(str,[fid]+[z for e in E for z in e])))
assert fid==353 and len(data)==3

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
int pc[F+1],u[H],v[H],deg[15],pr[7],su[8],ix[15][7];
vector<int> inc[15];
struct Cut{uint16_t x,y;};
using Dom=array<vector<Cut>,H>;
int shore(int z,Cut c){return z<7?c.x:c.y;}
int forbid(int z,Cut c){return z<7?((c.x>>z&1)?c.y&P:0):((c.y>>z&1)?c.x>>7:0);}
int need(int z){return max(0,4-deg[z]);}
Dom domains(){
    fill(deg,deg+15,0);fill(pr,pr+7,0);fill(su,su+8,0);
    for(auto& t:inc)t.clear();
    int lo[H],hi[H];
    for(int i=0;i<H;i++){
        int a=u[i],b=v[i];deg[a]++;deg[b]++;pr[b]|=1<<a;su[a-7]|=1<<b;
        inc[a].push_back(i);inc[b].push_back(i);ix[a][b]=i;
    }
    for(int i=0;i<H;i++){lo[i]=2+(deg[u[i]]==1);hi[i]=11-(deg[v[i]]==1);}
    for(bool change=true;change;){
        change=false;
        for(int z=0;z<15;z++){
            int cap=14-need(z);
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
        int r=b&(b-1),t=__builtin_ctz(b);
        nb[b]=nb[r]|su[t];db[b]=db[r]|(nb[r]&su[t]);dr[b]=dr[r]+need(7+t);mr[b]=max(mr[r],need(7+t));
    }
    for(int b=1;b<128;b++){
        int r=b&(b-1),t=__builtin_ctz(b);
        pn[b]=pn[r]|pr[t];dc[b]=dc[r]+need(t);mc[b]=max(mc[r],need(t));
    }
    Dom D;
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
    return D;
}
struct Join{
    const Dom &D;
    array<array<vector<char>,2>,H> memo{};
    Join(const Dom& d):D(d){}
    const vector<char>& message(int z,int parent){
        auto &ans=memo[parent][z>=7];if(!ans.empty())return ans;
        vector<vector<int>> lists;
        for(int i:inc[z])if(i!=parent){
            const auto &ok=message(z^u[i]^v[i],i);
            vector<int> a;
            for(int j=0;j<(int)ok.size();j++)if(ok[j])a.push_back(shore(z,D[i][j]));
            sort(a.begin(),a.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
            a.erase(unique(a.begin(),a.end()),a.end());
            vector<int> mins;
            for(int b:a)if(none_of(mins.begin(),mins.end(),[&](int t){return (b&t)==t;}))mins.push_back(b);
            lists.push_back(move(mins));
        }
        sort(lists.begin(),lists.end(),[](auto& a,auto& b){return a.size()<b.size();});
        int available=(z<7?P:Q)^(1<<z);
        auto dfs=[&](auto&& self,int j,int used)->bool{
            if(pc[available&~used]<need(z))return false;
            if(j==(int)lists.size())return true;
            for(int b:lists[j])if(!(b&used)&&self(self,j+1,b|used))return true;
            return false;
        };
        map<int,bool> remembered;
        for(auto c:D[parent]){
            int b=shore(z,c);
            auto it=remembered.find(b);
            if(it==remembered.end())it=remembered.emplace(b,dfs(dfs,0,b)).first;
            ans.push_back(it->second);
        }
        return ans;
    }
    bool run(Dom& K){
        for(int i=0;i<H;i++){
            const auto &a=message(u[i],i),&b=message(v[i],i);
            for(int j=0;j<(int)a.size();j++)if(a[j]&&b[j])K[i].push_back(D[i][j]);
            if(K[i].empty())return false;
        }
        return true;
    }
};
using Rows=array<int,15>;
int rowdeg[15],demand[2][256],small[4][256];
vector<int> subsets[2];
Rows full;
bool hall(const Rows& A,int side){
    int n=side?8:7,o=side?7:0;
    for(int j=o;j<o+n;j++)if(pc[A[j]]<rowdeg[j])return false;
    for(int t:subsets[side]){
        int s=0;for(int j=o;j<o+n;j++)s+=small[rowdeg[j]][A[j]&t];
        if(s<demand[side][t])return false;
    }
    return true;
}
Rows impose(Rows A,Cut c){
    for(int z=0;z<15;z++)A[z]&=~forbid(z,c);
    return A;
}
int nodes;
int search(Dom D){
    if(++nodes>1500)return -1;
    for(;;){
        Rows A=full;int chosen=-1;bool changed=false;
        for(int i=0;i<H;i++){
            if(D[i].empty())return 0;
            Rows common=full;
            for(auto c:D[i])for(int z=0;z<15;z++)common[z]&=forbid(z,c);
            for(int z=0;z<15;z++)A[z]&=~common[z];
        }
        if(!hall(A,0)||!hall(A,1))return 0;
        for(int i=0;i<H;i++){
            auto& L=D[i];size_t old=L.size();
            int banX=0,banY=0;
            for(int j=0;j<H;j++)if(i!=j&&D[j].size()==1){
                if(v[i]==v[j])banX|=D[j][0].x;
                if(u[i]==u[j])banY|=D[j][0].y;
            }
            L.erase(remove_if(L.begin(),L.end(),[&](Cut c){
                if((c.x&banX)||(c.y&banY))return true;
                Rows B=impose(A,c);
                return !hall(B,0)||!hall(B,1);
            }),L.end());
            if(L.empty())return 0;
            changed|=old!=L.size();
            if(L.size()>1&&(chosen<0||L.size()<D[chosen].size()))chosen=i;
        }
        if(changed)continue;
        if(chosen<0)return 1;
        auto options=move(D[chosen]);
        for(auto c:options){
            D[chosen]={c};int t=search(D);
            if(t!=0)return t;
        }
        return 0;
    }
}
using Group=vector<vector<int>>;
int main(){
    for(int i=1;i<=F;i++)pc[i]=pc[i&(i-1)]+1;
    for(int k=0;k<4;k++)for(int t=0;t<256;t++)small[k][t]=min(k,pc[t]);
    for(int z=0;z<15;z++)full[z]=(z<7?127:255)^(1<<(z<7?z:z-7));
    int id;
    while(cin>>id){
        for(int i=0;i<H;i++)cin>>u[i]>>v[i];
        Dom D=domains(),K;
        assert(Join(D).run(K));
        int sum=0;for(auto& t:K)sum+=t.size();
        assert(sum==(id==337?4000:id==344?1718:2732));
        for(int side=0;side<2;side++){
            int n=side?8:7,o=side?7:0,pos=0;
            subsets[side].clear();
            for(int i=0;i<n;i++)if(need(o+i))pos|=1<<i;
            for(int t=1;t<(1<<n);t++){
                demand[side][t]=demand[side][t&(t-1)]+need(o+__builtin_ctz(t));
                if(!(t&~pos))subsets[side].push_back(t);
            }
            sort(subsets[side].begin(),subsets[side].end(),[&](int a,int b){
                return demand[side][a]>demand[side][b];});
        }
        map<int,Group> L[2];
        for(int side=0;side<2;side++){
            int n=side?8:7,o=side?7:0;
            for(int active=0;active<(1<<n);active++)if(pc[active]==4){
                for(int j=0;j<n;j++)rowdeg[o+j]=3-((active>>j)&1);
                auto& G=L[side][active];G.resize(H);
                map<pair<int,int>,bool> cache;
                for(int i=0;i<H;i++)for(int j=0;j<(int)K[i].size();j++){
                    Cut c=K[i][j];auto key=side?make_pair(c.y>>7,c.x>>7):make_pair(c.x&P,c.y&P);
                    auto it=cache.find(key);
                    if(it==cache.end())it=cache.emplace(key,hall(impose(full,c),side)).first;
                    if(it->second)G[i].push_back(j);
                }
            }
        }
        int individual=0,joined=0,solutions=0,unknown=0,nn=0,maxnodes=0;
        for(auto& [a,g]:L[0])for(auto& [b,h]:L[1]){
            array<vector<int>,H> I;bool ok=true;
            for(int i=0;i<H;i++){
                set_intersection(g[i].begin(),g[i].end(),h[i].begin(),h[i].end(),back_inserter(I[i]));
                if(I[i].empty()){ok=false;break;}
            }
            if(!ok)continue;
            array<int,4> left{},right{};int j=0,k=0;
            for(int z=0;z<15;z++){
                int mark=z<7?((a>>z)&1):((b>>(z-7))&1);
                rowdeg[z]=3-mark;
                if(mark){if(z<7)left[j++]=z;else right[k++]=z-7;}
            }
            do{
                Dom C;bool all=true;
                for(int i=0;i<H;i++){
                    for(int t:I[i]){
                        auto c=K[i][t];int w=c.x&P,z=c.y>>7,sp=7-pc[w]-pc[c.y&P];
                        if((w&&pc[w&a]<3-sp)||(z&&pc[z&b]<1+sp))continue;
                        bool cross=false;
                        for(int f=0;f<4;f++)if((w>>left[f])&(z>>right[f])&1){cross=true;break;}
                        if(!cross)C[i].push_back(c);
                    }
                    if(C[i].empty()){all=false;break;}
                }
                if(!all)continue;
                individual++;Dom J;if(!Join(C).run(J))continue;
                joined++;nodes=0;int t=search(move(J));
                nn+=nodes;maxnodes=max(maxnodes,nodes);solutions+=t==1;unknown+=t<0;
            }while(next_permutation(right.begin(),right.end()));
        }
        cout<<"forest "<<id<<" individual "<<individual<<" fixed-matching tree join "<<joined
            <<" common-degree completions (placement count) "<<solutions<<" undecided "<<unknown
            <<" search nodes "<<nn<<" max per placement "<<maxnodes<<endl;
        assert(individual==(id==337?162:id==344?1972:84));
    }
}
'''
with tempfile.TemporaryDirectory(prefix="matching-finish-") as tmp:
    w=Path(tmp);(w/"finish.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","finish.cpp","-o","finish"],
                   cwd=w,check=True)
    subprocess.run(["./finish"],cwd=w,input="\n".join(data),text=True,check=True)
```

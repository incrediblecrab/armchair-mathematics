```python
from collections import Counter
from itertools import combinations
from pathlib import Path
import networkx as nx
import subprocess, tempfile, shutil

def code(T, P, v, parent):
    return ("p" if v in P else "q")+"("+''.join(sorted(
        code(T,P,w,v) for w in T[v] if w!=parent))+")"

trees=[(1,0,()),(0,1,())]
seen=set()
for m in range(2,10):
    for T in nx.nonisomorphic_trees(m):
        if m+sum(d==1 for _,d in T.degree())>11: continue
        col=nx.bipartite.color(T)
        for s in (0,1):
            P=sorted(v for v in T if col[v]==s)
            Q=sorted(set(T)-set(P))
            if max(len(P),len(Q))>5: continue
            key=min(code(T,set(P),v,None) for v in T)
            if key not in seen:
                seen.add(key)
                trees.append((len(P),len(Q),tuple((i,j) for i,x in enumerate(P)
                              for j,y in enumerate(Q) if T.has_edge(x,y))))
trees.sort()
def forest(p,q,n,i=0):
    if n==0:
        if p==q==0: yield ()
        return
    if not n<=p+q<=9*n or max(p,q)>5*n: return
    for j in range(i,len(trees)):
        a,b,_=trees[j]
        if a<=p and b<=q:
            for rest in forest(p-a,q-b,n-1,j): yield (j,)+rest

data=[]
for p,h in [(7,12),(7,13),(6,13)]:
    q=15-p
    for fid,F in enumerate(forest(p,q,15-h)):
        E=[]; a=0; b=p
        for j in F:
            np,nq,L=trees[j]
            E.extend((b+y,a+x) for x,y in L)
            a+=np; b+=nq
        assert (a,b,len(E))==(p,15,h)
        data.append(' '.join(map(str,[p,h,fid]+[v for e in E for v in e])))

src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int F=32767;
using Bs=array<uint64_t,512>;
int pc[F+1],p,h,P,Q,d[15],u[14],v[14],lo[14],hi[14],pr[15],su[15],ix[15][15];
int nb[512],dbl[512],pn[512],dr[512],dc[512],mr[512],mc[512];
vector<int> inc[15]; bool visited[15];
struct Cut{uint16_t x,y;};
using Dom=array<vector<Cut>,14>;
void setb(Bs& a,int b){a[b>>6]|=1ULL<<(b&63);}
bool get(const Bs& a,int b){return (a[b>>6]>>(b&63))&1;}
void up(Bs& a){
    for(auto &b:a){
        b|=(b&0x5555555555555555ULL)<<1;
        b|=(b&0x3333333333333333ULL)<<2;
        b|=(b&0x0f0f0f0f0f0f0f0fULL)<<4;
        b|=(b&0x00ff00ff00ff00ffULL)<<8;
        b|=(b&0x0000ffff0000ffffULL)<<16;
        b|=b<<32;
    }
    for(int k=1;k<512;k*=2)for(int b=0;b<512;b+=2*k)
        for(int j=0;j<k;j++)a[b+k+j]|=a[b+j];
}
vector<int> minimal(Bs a){
    Bs s=a;up(s);vector<int> r;
    for(int i=0;i<512;i++)for(auto t=a[i];t;t&=t-1){
        int b=64*i+__builtin_ctzll(t);bool ok=true;
        for(int m=b;m;m&=m-1)if(get(s,b^(m&-m))){ok=false;break;}
        if(ok)r.push_back(b);
    }
    return r;
}
// Tree message: parent-edge options individually extendible through z's subtree.
bool msg(int z,int parent,Dom& a){
    visited[z]=true; int side=z<p?P:Q;
    vector<vector<int>> lists;
    for(int i:inc[z])if(i!=parent){
        if(!msg(z^u[i]^v[i],i,a))return false;
        Bs s{};for(auto c:a[i])setb(s,z<p?c.x:c.y);
        lists.push_back(minimal(s));
    }
    int need=max(0,4-d[z]),avail=side^(1<<z);
    if(need){
        vector<int>L;
        for(int b=avail;b;b=(b-1)&avail)if(pc[b]==need)L.push_back(b);
        if(L.empty())return false;
        lists.push_back(move(L));
    }
    sort(lists.begin(),lists.end(),[](auto& a,auto& b){return a.size()<b.size();});
    vector<int> unions={0};
    for(auto& L:lists){
        Bs s{};bool any=false;
        for(int b:unions)for(int t:L)if(!(b&t)){setb(s,b|t);any=true;}
        if(!any)return false;
        unions=minimal(s);
    }
    if(parent<0)return true;
    Bs s{};for(int b:unions)setb(s,b);up(s);
    auto& D=a[parent];
    D.erase(remove_if(D.begin(),D.end(),[&](Cut c){return !get(s,F^(z<p?c.x:c.y));}),D.end());
    return !D.empty();
}
bool join(Dom a){
    fill(visited,visited+15,false);
    for(int z=0;z<15;z++)if(d[z]==1&&!visited[z]&&!msg(z,-1,a))return false;
    return true;
}
int main(){
    for(int b=1;b<=F;b++)pc[b]=pc[b&(b-1)]+1;
    int id;
    map<pair<int,int>,array<int,7>> stats;
    map<pair<int,int>,vector<int>> pureids,allids;
    while(cin>>p>>h>>id){
        auto K=make_pair(p,h);auto& st=stats[K];st[0]++;
        int q=15-p;P=(1<<p)-1;Q=F^P;
        for(auto& L:inc)L.clear();
        fill(d,d+15,0);fill(pr,pr+15,0);fill(su,su+15,0);
        for(int i=0;i<h;i++){
            cin>>u[i]>>v[i];int z=u[i],t=v[i];
            inc[z].push_back(i);inc[t].push_back(i);d[z]++;d[t]++;
            pr[t]|=1<<z;su[z]|=1<<t;ix[z][t]=i;
        }
        int ex[2]={};for(int z=0;z<15;z++)ex[z>=p]+=max(0,d[z]-4);
        if(ex[0]>h-4-p||ex[1]>h-4-q)continue;
        bool ok=true,change=true;
        for(int i=0;i<h;i++){lo[i]=2+(d[u[i]]==1);hi[i]=11-(d[v[i]]==1);}
        while(change&&ok){
            change=false;
            for(int z=0;z<15;z++){
                int rem=14-max(0,4-d[z]);
                for(int i:inc[z])rem-=z<p?lo[i]:13-hi[i];
                if(rem<0){ok=false;break;}
                for(int i:inc[z]){
                    if(z<p&&lo[i]+rem<hi[i]){hi[i]=lo[i]+rem;change=true;}
                    if(z>=p&&hi[i]-rem>lo[i]){lo[i]=hi[i]-rem;change=true;}
                }
            }
        }
        if(!ok)continue;st[1]++;
        for(int b=1;b<(1<<q);b++){
            int r=b&(b-1),t=p+__builtin_ctz(b);
            nb[b]=nb[r]|su[t];dbl[b]=dbl[r]|(nb[r]&su[t]);
            dr[b]=dr[r]+max(0,4-d[t]);mr[b]=max(mr[r],max(0,4-d[t]));
        }
        for(int b=1;b<(1<<p);b++){
            int r=b&(b-1),t=__builtin_ctz(b);
            pn[b]=pn[r]|pr[t];
            dc[b]=dc[r]+max(0,4-d[t]);mc[b]=max(mc[r],max(0,4-d[t]));
        }
        Dom pure,all;
        for(int s=0;s<=F;s++)if(pc[s]==2){
            int sp=pc[s&P],sq=2-sp,rem=F^s;
            for(int x=(rem-1)&rem;x;x=(x-1)&rem){
                int y=rem^x,b=x>>p,c=y&P,hit=nb[b]&c;
                if(pc[hit]!=1||(hit&dbl[b]))continue;
                int t=__builtin_ctz(hit),z=__builtin_ctz(pr[t]&x),i=ix[z][t];
                if(pc[x]<lo[i]||pc[x]>hi[i])continue;
                int W=x&P,Z=y>>p,qa=q-pc[Z],pa=p-pc[W];
                if(pc[nb[b]]+sq<3||pc[pn[c]]+sp<3)continue;
                if(mr[b]>qa-1||mc[c]>pa-1||dr[b]>3*qa||dc[c]>3*pa)continue;
                int rd=pc[W]*max(0,4-(p-pc[c])),cd=pc[Z]*max(0,4-(q-pc[b]));
                if(rd+cd>4)continue;
                if(W&&Z){
                    int lw=3-sp,lz=3-sq;
                    if(rd>lw||cd>lz||qa<lw||pa<lz||dr[b]>3*qa-lw||dc[c]>3*pa-lz)continue;
                }
                Cut C={(uint16_t)x,(uint16_t)y};
                all[i].push_back(C);if(!W||!Z)pure[i].push_back(C);
            }
        }
        bool A=true,B=true;
        for(int i=0;i<h;i++){A&=!pure[i].empty();B&=!all[i].empty();}
        if(A){st[2]++;if(join(pure)){st[3]++;pureids[K].push_back(id);}}
        if(B){st[4]++;if(join(all)){st[5]++;allids[K].push_back(id);}}
    }
    for(auto& kv:stats){
        auto K=kv.first;cout<<"p,h "<<K.first<<","<<K.second<<" | total,size-packed,pure-individual,pure-join,all-individual,all-join:";
        for(int i=0;i<6;i++)cout<<" "<<kv.second[i];
        cout<<"\npure IDs:";for(int i:pureids[K])cout<<" "<<i;
        cout<<"\nall IDs:";for(int i:allids[K])cout<<" "<<i;cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="fourlight-join-") as tmp:
    w=Path(tmp)
    (w/"a.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","a.cpp","-o","a"],cwd=w,check=True)
    subprocess.run(["./a"],cwd=w,input="\n".join(data),text=True,check=True)
```

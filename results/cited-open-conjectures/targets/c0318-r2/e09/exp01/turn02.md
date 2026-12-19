```python
from pathlib import Path
import numpy as np
import subprocess, shutil

w = Path("kalai15_three_stars_wdx9sj23").resolve()
typ = np.load(w/"types.npy")
fans = np.load(w/"fans.npy")
crit = np.load(w/"critical.npy")
rows = np.setdiff1d(np.flatnonzero(typ & 4), fans).astype("<i4")
np.save(w/"rows.npy", rows)
np.load(w/"words.npy").astype("<u8").tofile(w/"words.bin")
typ.tofile(w/"types.bin")
rows.tofile(w/"rows.bin")
crit.astype("<i4").tofile(w/"critical.bin")
initial = np.column_stack([np.where(typ[rows]&k, rows, -1) for k in (1,2)])
initial.astype("<i4").tofile(w/"initial.bin")
assert len(rows)==208010

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Mask { U l,h; };
Mask operator|(Mask a,Mask b){return {a.l|b.l,a.h|b.h};}
bool meets(Mask a, Mask b){return (a.l&b.l)||(a.h&b.h);}
template<class T> vector<T> readbin(string s){
    ifstream f(s,ios::binary|ios::ate); assert(f.good());
    size_t n=f.tellg(); assert(n%sizeof(T)==0); vector<T> v(n/sizeof(T));
    f.seekg(0); f.read((char*)v.data(),n); assert(f.good()); return v;
}
template<class T> void savebin(string s,const vector<T>&v){
    ofstream f(s,ios::binary); f.write((const char*)v.data(),v.size()*sizeof(T)); assert(f.good());
}
struct Index {
    int n,blocks;
    vector<array<U,90>> w;
    Index(const vector<Mask>&v):n(v.size()),blocks((n+63)/64),w(blocks){
        for(int i=0;i<n;++i){
            U b=U(1)<<(i%64);
            for(U x=v[i].l;x;x&=x-1) w[i/64][__builtin_ctzll(x)]|=b;
            for(U x=v[i].h;x;x&=x-1) w[i/64][64+__builtin_ctzll(x)]|=b;
        }
    }
    template<class Emit> void sample(Mask m,mt19937 &rng,int rounds,int quota,Emit emit) const{
        int d[48],nd=0;
        for(U x=m.l;x;x&=x-1)d[nd++]=__builtin_ctzll(x);
        for(U x=m.h;x;x&=x-1)d[nd++]=64+__builtin_ctzll(x);
        for(int s=0;s<rounds;++s){
            int p=rng()%blocks, picked=0;
            for(int t=0;t<blocks && picked<quota;++t){
                const U* z=w[p].data(); U bad=0;
                for(int k=0;k<nd;++k) bad|=z[d[k]];
                U ok=~bad;
                if(p+1==blocks && n%64) ok&=(U(1)<<(n%64))-1;
                while(ok && picked<quota){
                    emit(64*p+__builtin_ctzll(ok)); ok&=ok-1; ++picked;
                }
                if(++p==blocks)p=0;
            }
            if(picked<quota)break;
        }
    }
};
struct HK {
    vector<vector<int>> adj;
    vector<int> L,R,dist,cur; int cutoff;
    HK(int n):adj(n),L(n,-1),R(n,-1),dist(n),cur(n){}
    bool bfs(){
        queue<int> q; fill(dist.begin(),dist.end(),-1);
        for(int i=0;i<(int)L.size();++i) if(L[i]<0){q.push(i);dist[i]=0;}
        cutoff=INT32_MAX;
        while(!q.empty()){
            int u=q.front();q.pop(); if(dist[u]>=cutoff)continue;
            for(int j:adj[u]){
                int v=R[j]; if(v<0)cutoff=dist[u]+1;
                else if(dist[v]<0){dist[v]=dist[u]+1;q.push(v);}
            }
        }
        return cutoff<INT32_MAX;
    }
    bool dfs(int u){
        for(int& k=cur[u];k<(int)adj[u].size();++k){
            int j=adj[u][k],v=R[j];
            if(v<0 ? dist[u]+1==cutoff : dist[v]==dist[u]+1 && dfs(v)){
                L[u]=j;R[j]=u;return true;
            }
        }
        dist[u]=-1;return false;
    }
    void run(){
        while(bfs()){
            fill(cur.begin(),cur.end(),0);
            for(int i=0;i<(int)L.size();++i)if(L[i]<0)dfs(i);
        }
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    int s=stoi(argv[1]), rounds=stoi(argv[5]); mt19937 rng(stoul(argv[4]));
    bool relax=stoi(argv[6]);
    auto T=readbin<Mask>("words.bin"); auto typ=readbin<uint8_t>("types.bin");
    auto row=readbin<int>("rows.bin"); auto crit=readbin<array<int,2>>("critical.bin");
    auto P=readbin<array<int,2>>(argv[2]);
    assert(P.size()==row.size());
    vector<int> ri,ci;
    for(int i=0;i<(int)row.size();++i) if(!(typ[row[i]]&(1<<s)))ri.push_back(i);
    for(int i=0;i<(int)T.size();++i)
        if(typ[i]==(1<<s) && i!=crit[0][s] && i!=crit[1][s])ci.push_back(i);
    shuffle(ri.begin(),ri.end(),rng);shuffle(ci.begin(),ci.end(),rng);
    int n=ci.size();assert(int(ri.size())==n); vector<int> where(T.size(),-1);
    vector<Mask> rm(n),cm(n);
    for(int i=0;i<n;++i){
        int r=ri[i],o=P[r][1-s];rm[i]=T[row[r]];
        if(o>=0 && (!relax || P[r][s]>=0))rm[i]=rm[i]|T[o];
        cm[i]=T[ci[i]];where[ci[i]]=i;
    }
    HK g(n);
    for(int i=0;i<n;++i){
        int id=P[ri[i]][s];
        if(id>=0){int j=where[id]; assert(j>=0 && g.R[j]<0);
            if(!meets(rm[i],cm[j])){g.L[i]=j;g.R[j]=i;}
        }
    }
    Index cidx(cm),ridx(rm);
    for(int i=0;i<n;++i)
        cidx.sample(rm[i],rng,rounds,6,[&](int j){g.adj[i].push_back(j);});
    for(int j=0;j<n;++j)
        ridx.sample(cm[j],rng,rounds,6,[&](int i){g.adj[i].push_back(j);});
    g.run();
    int miss=0,isol=0,qmiss=0,conflict=0;
    for(int i=0;i<n;++i){
        int r=ri[i],j=g.L[i]; P[r][s]=j<0?-1:ci[j];
        if(j<0){++miss;isol+=g.adj[i].empty();qmiss+=typ[row[r]]==4;continue;}
        assert(!meets(T[row[r]],cm[j]));
        int o=P[r][1-s]; if(o>=0 && meets(T[o],cm[j])){
            assert(relax && typ[row[r]]==4);P[r][1-s]=-1;++conflict;
        }
    }
    savebin(argv[3],P);
    cout<<"side "<<"AB"[s]<<" missing "<<miss<<" (Q "<<qmiss<<", isolated "<<isol
        <<"), opposite entries released "<<conflict<<endl;
}
'''
(w/"match.cpp").write_text(src)
subprocess.run([shutil.which("g++"),"-O3","-std=c++17","match.cpp","-o","match"],
               cwd=w,check=True)
for args in [(0,"initial.bin","first.bin",51247,7,0),
             (1,"first.bin","second.bin",79153,7,0)]:
    subprocess.run(["./match",*map(str,args)], cwd=w,check=True)
P=np.fromfile(w/"second.bin",dtype="<i4").reshape(-1,2)
print("Assigned A,B:",(P>=0).sum(axis=0).tolist(),"out of",len(rows),"noncritical rows")
```

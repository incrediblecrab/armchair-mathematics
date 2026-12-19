```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import shutil
import subprocess

# Split the labeled candidates for an S_m-supported row into interior
# centers and private centers (at least one swapped position outside S_m).
# A private center covers exactly one S_m row. Fix a trial interior packing,
# then solve for all remaining rows jointly, allowing every private candidate.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
const U I=0xfedcba9876543210ULL;
int at(U x,int i){return (x>>(4*i))&15;}
U sw(U x,int i,int j){U d=at(x,i)^at(x,j);return x^(d<<(4*i))^(d<<(4*j));}
U prod(U a,U b){U v=0;for(int i=0;i<16;++i)v|=U(at(b,at(a,i)))<<(4*i);return v;}
struct Hash {size_t operator()(U x)const{
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}};
double sec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Rel {int a,b,c,d;bool triple;};
struct Edge {int to,r;};

int main(int argc,char**argv){
    int m=stoi(argv[1]),branch=stoi(argv[2]),seed=stoi(argv[3]);
    double budget=stod(argv[4]);
    mt19937 rng(seed);
    U p=I;
    vector<vector<int>> cycles=branch==5?vector<vector<int>>{{0,1,2,3,4}}:vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles) for(int j=0;j<(int)cy.size();++j)
        p=(p&~(15ULL<<(4*cy[j])))|(U(cy[(j+1)%cy.size()])<<(4*cy[j]));
    vector<pair<int,int>> Tin,priv,all;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){
        all.emplace_back(i,j);
        if(j<m)Tin.emplace_back(i,j);
    }
    // Mixed color (external a, internal i) gets number (a-m)*m+i.
    for(int a=m;a<16;++a)for(int i=0;i<m;++i)priv.emplace_back(i,a);
    for(int a=m;a<16;++a)for(int b=a+1;b<16;++b)priv.emplace_back(a,b);
    int K=priv.size();
    assert(K+(int)Tin.size()==120);
    vector<U> row,base;
    unordered_set<U,Hash> seen;
    for(U pin:{I,p})
      for(int b=1;b<m;++b)for(int d=b+1;d<m;++d)for(int f=d+1;f<m;++f)
      for(int a=0;a<b;++a)for(int h=0;h<d;++h)for(int e=0;e<f;++e){
        U q=sw(sw(sw(I,a,b),h,d),e,f),g=prod(q,pin);
        if(seen.insert(g).second){row.push_back(g);base.push_back(q);}
      }
    vector<U> core;
    unordered_set<U,Hash> occ;
    occ.reserve(row.size()*6);
    auto add_core=[&](U x){
        core.push_back(x);
        for(auto [i,j]:Tin){bool ok=occ.insert(sw(x,i,j)).second;assert(ok);}
    };
    add_core(I);add_core(p);
    vector<int> ord(row.size());iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),rng);
    for(int r:ord)if(!occ.count(row[r])){
        int cl[16],sz[16]={};
        fill(cl,cl+16,-1);
        for(int i=0;i<m;++i)if(cl[i]<0){
            int j=i;do{cl[j]=i;++sz[i];j=at(base[r],j);}while(j!=i);
        }
        vector<pair<int,U>> opts;
        for(auto [i,j]:Tin)if(cl[i]!=cl[j])
            opts.emplace_back(65536*sz[cl[i]]*sz[cl[j]]+int(rng()&65535),sw(row[r],i,j));
        sort(opts.rbegin(),opts.rend());
        for(auto [rank,x]:opts){
            bool ok=true;
            for(auto [i,j]:Tin)if(occ.count(sw(x,i,j))){ok=false;break;}
            if(ok){add_core(x);break;}
        }
    }
    vector<U> rem;
    unordered_map<U,int,Hash> index;
    index.reserve(row.size());
    for(U g:row)if(!occ.count(g)){index.emplace(g,(int)rem.size());rem.push_back(g);}
    decltype(occ)().swap(occ);decltype(seen)().swap(seen);
    // Each clique of residual neighbors of an internal even permutation
    // needs different private swap labels. Check length-two vertices at
    // both pins; an excess rules out only this particular frozen core.
    int peak=0;U peakvertex=0;
    for(U pin:{I,p})for(int b=1;b<m;++b)for(int d=b+1;d<m;++d)
      for(int a=0;a<b;++a)for(int c=0;c<d;++c){
        U h=prod(sw(sw(I,a,b),c,d),pin);int z=0;
        for(auto [i,j]:Tin)z+=index.count(sw(h,i,j));
        if(z>peak){peak=z;peakvertex=h;}
      }
    cout<<"branch "<<branch<<" m "<<m<<" seed "<<seed<<" rows "<<row.size()
        <<" interior-centers "<<core.size()<<" residual "<<rem.size()<<" private-labels "<<K
        <<" largest-tested-residual-clique "<<peak<<" vertex "<<hex<<peakvertex<<dec<<endl;
    if(peak>K){cout<<"FROZEN-CORE-OBSTRUCTION (not unrestricted UNSAT)"<<endl;return 0;}

    // Distinct residual rows have even relative parity. Private decoration
    // cannot reduce their distance. Only a 3-cycle or (2,2) can conflict.
    // The identical private swap is forbidden for either type. Different
    // swaps can conflict only if both use the same single exterior point:
    // on a triple both interior labels must be in the triple; on a double
    // transposition the labels must be partners of one swapped pair.
    vector<Rel> rel;
    for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k){
        rel.push_back({i,j,j,k,true});rel.push_back({i,j,i,k,true});
        for(int l=k+1;l<m;++l){
            rel.push_back({i,j,k,l,false});rel.push_back({i,k,j,l,false});rel.push_back({i,l,j,k,false});
        }
    }
    vector<array<int8_t,2>> extra(rel.size()*K,{-1,-1});
    for(int t=0;t<(int)rel.size();++t){
        auto [a,b,c,d,tri]=rel[t];
        for(int h=0;h<16-m;++h){
            int s=h*m;
            if(tri){
                extra[t*K+s+a]={(int8_t)(s+b),(int8_t)(s+d)};
                extra[t*K+s+b]={(int8_t)(s+a),(int8_t)(s+d)};
                extra[t*K+s+d]={(int8_t)(s+a),(int8_t)(s+b)};
            }else{
                extra[t*K+s+a][0]=s+b;extra[t*K+s+b][0]=s+a;
                extra[t*K+s+c][0]=s+d;extra[t*K+s+d][0]=s+c;
            }
        }
    }
    int N=rem.size();
    vector<vector<Edge>> adj(N);
    long long edges=0;
    for(int i=0;i<N;++i){
        U x=rem[i];
        for(int t=0;t<(int)rel.size();++t){
            auto [a,b,c,d,tri]=rel[t];
            U y=sw(sw(x,a,b),c,d);
            if(y<=x)continue;
            auto it=index.find(y);
            if(it==index.end())continue;
            int j=it->second;
            adj[i].push_back({j,t});adj[j].push_back({i,t});++edges;
        }
    }
    cout<<"residual pairs at distance 3 or 4 "<<edges<<endl;
    vector<int> col(N,-1),bad,pos(N,-1),order(N);
    vector<int16_t> cost(size_t(N)*K);
    auto sync=[&](int i){
        bool active=col[i]>=0 && cost[size_t(i)*K+col[i]]>0;
        if(active && pos[i]<0){pos[i]=bad.size();bad.push_back(i);}
        if(!active && pos[i]>=0){
            int j=bad.back();bad[pos[i]]=j;pos[j]=pos[i];bad.pop_back();pos[i]=-1;
        }
    };
    auto edit=[&](int v,int z,int dg){
        for(auto [j,t]:adj[v]){
            int16_t* a=&cost[size_t(j)*K];a[z]+=dg;
            auto e=extra[t*K+z];
            if(e[0]>=0)a[(int)e[0]]+=dg;
            if(e[1]>=0)a[(int)e[1]]+=dg;
            sync(j);
        }
    };
    iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
    stable_sort(order.begin(),order.end(),[&](int a,int b){return adj[a].size()>adj[b].size();});
    long long conflicts=0;
    auto choose=[&](int v,int old){
        int score=INT32_MAX,best=-1;
        for(int k=0;k<K;++k)if(k!=old){
            int s=65536*int(cost[size_t(v)*K+k])+int(rng()&65535);
            if(s<score){score=s;best=k;}
        }
        return best;
    };
    for(int v:order){
        int z=choose(v,-1);conflicts+=cost[size_t(v)*K+z];col[v]=z;edit(v,z,1);sync(v);
    }
    long long best=conflicts,step=0,last=0;
    vector<int> saved=col;
    cout<<"initial conflicting pairs "<<conflicts<<endl;
    double end=sec()+budget;
    while(conflicts && sec()<end){
        assert(!bad.empty());
        int v=bad[rng()%bad.size()],old=col[v],z=choose(v,old);
        if(step-last>2000 && (rng()%80)==0)z=rng()%K;
        conflicts+=cost[size_t(v)*K+z]-cost[size_t(v)*K+old];
        edit(v,old,-1);col[v]=z;edit(v,z,1);sync(v);++step;
        if(conflicts<best){best=conflicts;last=step;if(best<100 || best%100==0)saved=col;}
    }
    if(!conflicts) saved=col;
    cout<<"repair steps "<<step<<" best conflicting pairs "<<best<<endl;
    // Keep an independent subset if interrupted, then verify literally in
    // S16 by swapping every pair of direct-image positions and sorting.
    vector<U> centers=core;
    vector<bool> kept(N,false);
    for(int i:order){
        int z=saved[i];bool ok=true;
        for(auto [j,t]:adj[i])if(kept[j]){
            auto e=extra[t*K+z];
            if(saved[j]==z||saved[j]==e[0]||saved[j]==e[1]){ok=false;break;}
        }
        if(ok){auto [a,b]=priv[z];centers.push_back(sw(rem[i],a,b));kept[i]=true;}
    }
    decltype(adj)().swap(adj);
    vector<U> odd;odd.reserve(120*centers.size());
    for(U x:centers){
        int mask=0,par=0;
        for(int i=0;i<16;++i){mask|=1<<at(x,i);for(int j=0;j<i;++j)par^=at(x,j)>at(x,i);}
        assert(mask==65535 && !par);
        for(auto [i,j]:all){
            U clear=~((15ULL<<(4*i))|(15ULL<<(4*j)));
            odd.push_back((x&clear)|(U(at(x,i))<<(4*j))|(U(at(x,j))<<(4*i)));
        }
    }
    sort(odd.begin(),odd.end());assert(adjacent_find(odd.begin(),odd.end())==odd.end());
    int hits=0;for(U g:row)hits+=binary_search(odd.begin(),odd.end(),g);
    assert(hits==(int)(row.size()-N+count(kept.begin(),kept.end(),true)));
    if(!conflicts)assert(hits==(int)row.size());
    sort(centers.begin(),centers.end());ofstream f(argv[5],ios::binary);
    for(U x:centers)for(int i=0;i<16;++i)f.put(char(at(x,i)));
    f.close();assert(f.good());
    cout<<"CERTIFIED rows "<<hits<<"/"<<row.size()<<" centers "<<centers.size()
        <<" globally distinct odd neighbors "<<odd.size()<<endl;
}
'''
with TemporaryDirectory(prefix="s16-private-") as tmp:
    wd = Path(tmp)
    (wd/"x.cpp").write_text(source)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(wd/"x.cpp"), "-o", str(wd/"x")], check=True)
    start = monotonic()
    for m in (12, 13, 14, 15):
        for branch in (5, 42):
            left = 278 - (monotonic() - start)
            if left < 25:
                break
            cert = wd/f"{branch}-{m}.direct16"
            try:
                subprocess.run([str(wd/"x"), str(m), str(branch), str(160000+100*m+branch),
                                str(min(23, left/2)), str(cert)], check=True,
                               timeout=min(left, 58))
            except subprocess.TimeoutExpired:
                print("TIME LIMIT; no infeasibility inference", branch, m, flush=True)
            if cert.is_file():
                print("certificate SHA256", sha256(cert.read_bytes()).hexdigest(), flush=True)
```

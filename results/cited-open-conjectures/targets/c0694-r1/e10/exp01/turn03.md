```python
from pathlib import Path
import subprocess, shutil, hashlib
import numpy as np

D = Path("joint16-i38oomqn")
if not (D/"centers").is_file():
    raise SystemExit("Previous experiment files unavailable; the original patch was not supplied either.")
assert hashlib.sha256((D/"centers").read_bytes()).hexdigest() == "9f93d4fc27f2f6d9f79e810710099cd66c93621f99740d4bf6d370ac7998a12b"

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
vector<U> load(const char* p) {
    ifstream f(p,ios::binary|ios::ate); if(!f || f.tellg()%8) abort();
    vector<U> v(size_t(f.tellg())/8); f.seekg(0); f.read((char*)v.data(),8*v.size()); return v;
}
void save(const char* p,const vector<U>& v){
    ofstream f(p,ios::binary); f.write((const char*)v.data(),8*v.size()); if(!f) abort();
}
U hash64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Map {
    vector<U> keys; vector<int> val; size_t mask;
    Map(int b):keys(size_t(1)<<b),val(keys.size()),mask(keys.size()-1){}
    size_t slot(U x) const {
        size_t k=hash64(x)&mask;
        while(keys[k] && keys[k]!=x) k=(k+1)&mask;
        return k;
    }
    int get(U x) const {return val[slot(x)];}
    void put(U x,int v){
        size_t k=slot(x); if(keys[k] || !x || !v) abort(); keys[k]=x;val[k]=v;
    }
    void erase(U x){
        size_t k=slot(x); if(!keys[k]) abort();
        for(size_t j=(k+1)&mask;keys[j];j=(j+1)&mask){
            size_t h=hash64(keys[j])&mask;
            if(((j-h)&mask)>=((j-k)&mask)){keys[k]=keys[j];val[k]=val[j];k=j;}
        }
        keys[k]=0;val[k]=0;
    }
};
int a[120],b[120];
U sw(U p,int t){U d=((p>>a[t])^(p>>b[t]))&15;return p^(d<<a[t])^(d<<b[t]);}
struct Center {U p;vector<int> hits;bool live=false,locked=false;};
struct Choice {
    U p;array<int,32> blk;int k=0,score=0;uint32_t tie;
};
struct Search {
    vector<U> w; Map window,owner;
    vector<int> who; vector<Center> C;
    mt19937 rng; Clock::time_point end;
    long long nodes=0, successes=0, actualDel=0, cut=0;
    int allowance=0,firstNew,holes;
    Search(vector<U> rows,vector<U> patch,int bits,int seed,int seconds):
        w(move(rows)),window(20),owner(bits),who(w.size()),rng(seed),
        end(Clock::now()+chrono::seconds(seconds)),holes(w.size()){
        int h=0;
        for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){a[h]=4*i;b[h++]=4*j;}
        for(int i=0;i<(int)w.size();++i)window.put(w[i],i+1);
        C.push_back({});
        for(U p:patch){int id=append(p);C[id].locked=(id<=2);activate(id);}
    }
    int append(U p){
        Center c{p,{}};
        for(int t=0;t<120;++t)if(int x=window.get(sw(p,t)))c.hits.push_back(x-1);
        C.push_back(move(c));return (int)C.size()-1;
    }
    void activate(int i){
        if(C[i].live)abort();C[i].live=true;
        for(int t=0;t<120;++t)owner.put(sw(C[i].p,t),i);
        for(int r:C[i].hits){if(who[r])abort();who[r]=i;--holes;}
    }
    void deactivate(int i){
        if(!C[i].live)abort();C[i].live=false;
        for(int t=0;t<120;++t)owner.erase(sw(C[i].p,t));
        for(int r:C[i].hits){if(who[r]!=i)abort();who[r]=0;++holes;}
    }
    vector<Choice> choices(int r,int budget){
        vector<Choice> opts;
        for(int u=0;u<120;++u){
            Choice x; x.p=sw(w[r],u);
            int t=0;
            for(;t<120;++t){
                int v=owner.get(sw(x.p,t));if(!v)continue;
                if(C[v].locked || v>=firstNew)break;
                if(find(x.blk.begin(),x.blk.begin()+x.k,v)!=x.blk.begin()+x.k)continue;
                if(x.k==budget)break;
                x.blk[x.k++]=v;
            }
            if(t<120)continue;
            int lost=0,freeHits=0;
            for(int j=0;j<x.k;++j)lost+=C[x.blk[j]].hits.size();
            for(t=0;t<120;++t)if(int s=window.get(sw(x.p,t))){
                if(who[s-1])--lost;else ++freeHits;
            }
            x.score=8*lost + 2*x.k - min(5,freeHits);x.tie=rng();
            opts.push_back(x);
        }
        sort(opts.begin(),opts.end(),[](auto& x,auto& y){
            return x.score!=y.score?x.score<y.score:x.tie<y.tie;
        });
        return opts;
    }
    bool dfs(vector<int>& todo,int budget){
        int r=-1;
        for(auto it=todo.rbegin();it!=todo.rend();++it)if(!who[*it]){r=*it;break;}
        if(r<0)return true;
        if(!allowance)return false;
        --allowance;++nodes;
        auto opts=choices(r,budget);
        for(const auto& x:opts){
            size_t len=todo.size();
            for(int j=0;j<x.k;++j){
                int v=x.blk[j];deactivate(v);
                todo.insert(todo.end(),C[v].hits.begin(),C[v].hits.end());
            }
            int v=append(x.p);activate(v);
            if(dfs(todo,budget-x.k)){actualDel+=x.k;return true;}
            deactivate(v);C.pop_back();
            for(int j=0;j<x.k;++j)activate(x.blk[j]);
            todo.resize(len);
            if(!allowance)break;
        }
        return false;
    }
    void pass(int budget,int nodeLimit){
        if(budget>=32)abort();
        vector<int> pending;
        for(int i=0;i<(int)w.size();++i)if(!who[i])pending.push_back(i);
        shuffle(pending.begin(),pending.end(),rng);
        int startH=holes, tries=0;
        long long oldN=nodes,oldD=actualDel,oldS=successes,oldC=cut;
        for(int r:pending){
            if(who[r])continue;
            if(Clock::now()>=end)break;
            firstNew=C.size();allowance=nodeLimit;
            vector<int> todo{r};++tries;
            if(dfs(todo,budget))++successes;
            else if(!allowance)++cut;
        }
        cout<<"budget "<<budget<<" limit "<<nodeLimit<<" attempted "<<tries<<" successful "
            <<successes-oldS<<" cut "<<cut-oldC<<" search nodes "<<nodes-oldN
            <<" deleted in successful exchanges "<<actualDel-oldD<<" holes "<<startH<<" -> "<<holes<<endl;
    }
    void exportState(const char* cp,const char* hp){
        vector<U> v,h;for(auto& c:C)if(c.live)v.push_back(c.p);
        for(int i=0;i<(int)w.size();++i)if(!who[i])h.push_back(w[i]);
        save(cp,v);save(hp,h);
        cout<<"centers "<<v.size()<<" distinct global products "<<v.size()*120<<" holes "<<h.size()<<endl;
    }
};
int main(int argc,char** argv){
    if(argc<11 || (argc-9)%2) return 2;
    auto w=load(argv[1]),p=load(argv[2]),pins=load(argv[5]);
    if(p.size()<2 || p[0]!=pins.at(0) || p[1]!=pins.at(1))abort();
    Search s(move(w),move(p),atoi(argv[6]),atoi(argv[7]),atoi(argv[8]));
    for(int i=9;i<argc && s.holes && Clock::now()<s.end;i+=2)
        s.pass(atoi(argv[i]),atoi(argv[i+1]));
    s.exportState(argv[3],argv[4]);
}
'''
(D/"exchange.cpp").write_text(src)
exe = (D/"exchange").resolve()
subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17", str(D/"exchange.cpp"),
                "-o", str(exe)], check=True, timeout=60)
subprocess.run([str(exe), "window", "centers", "centers3", "holes3", "pins", "23", "160003", "215",
                "1","12", "2","25", "2","40", "3","50", "4","80", "6","120"],
               cwd=D, check=True, timeout=245)
print("new patch SHA256:", hashlib.sha256((D/"centers3").read_bytes()).hexdigest())
```

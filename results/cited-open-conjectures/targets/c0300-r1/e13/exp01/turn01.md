```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="ht30-", dir=".")).resolve()
print("Private experiment directory:", work, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
using Clock = chrono::steady_clock;
int first(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
int pc(L x){return __builtin_popcountll(x);}
U bit(int x){return U(1)<<x;}
struct G {array<U,17> a{};};
void edge(G& g,int x,int y){g.a[x]|=bit(y);g.a[y]|=bit(x);}
void del(G& g,int x,int y){g.a[x]^=bit(y);g.a[y]^=bit(x);}

// A directed edge and a choice of one incident face determine a rooted map.
// Its BFS code records every adjacency, not just a hash or a degree sequence.
string canon(const G& g,int n){
    int d[17],mx=0;
    for(int i=0;i<n;i++)mx=max(mx,d[i]=pop(g.a[i]));
    array<array<int,3>,180> flags;
    int nf=0,rank=-1;
    for(int x=0;x<n;x++)if(d[x]==mx)
      for(U B=g.a[x];B;B&=B-1){
        int y=first(B);
        for(U C=g.a[x]&g.a[y];C;C&=C-1){
            int z=first(C), r=32*d[y]+d[z];
            if(r>rank){rank=r;nf=0;}
            if(r==rank)flags[nf++]={x,y,z};
        }
      }
    string best;
    for(int k=0;k<nf;k++){
        auto [x,y,z]=flags[k];
        int id[17],ord[17],base[17],prev[17];
        fill(id,id+n,-1); id[x]=0;ord[0]=x;base[x]=y;prev[x]=z;
        char code[120]; int len=0,seen=1;
        for(int i=0;i<seen;i++){
            int u=ord[i],v=base[u],p=prev[u];
            code[len++]=char(d[u]);
            do{
                int q=first((g.a[u]&g.a[v])^bit(p));
                if(id[v]<0){
                    id[v]=seen;ord[seen++]=v;base[v]=u;prev[v]=q;
                }
                code[len++]=char(id[v]); p=v;v=q;
            }while(v!=base[u]);
        }
        assert(seen==n && len==7*n-12);
        if(best.empty() || memcmp(code,best.data(),len)<0)best.assign(code,len);
    }
    return best;
}
void dual(const G& g,ofstream& out){
    int owner[17][17],deg[30]={},nf=0;
    unsigned char a[30][3];
    memset(owner,-1,sizeof(owner));
    for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)if(g.a[i]&bit(j))
      for(int k=j+1;k<17;k++)if(g.a[i]&g.a[j]&bit(k)){
        int f=nf++;
        for(auto e:{pair<int,int>{i,j},{i,k},{j,k}}){
            int& h=owner[e.first][e.second];
            if(h<0)h=f;
            else{assert(deg[h]<3 && deg[f]<3);a[h][deg[h]++]=f;a[f][deg[f]++]=h;}
        }
      }
    assert(nf==30);for(int v:deg)assert(v==3);
    out.write(reinterpret_cast<char*>(a),90);
}
void generate(){
    G oct;for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(x/2!=y/2)edge(oct,x,y);
    vector<G> cur{oct};
    ofstream out("duals.bin",ios::binary);
    for(int n=6;n<17;n++){
        vector<G> next;unordered_set<string> seen;seen.reserve(6*cur.size()+1);
        for(auto& g:cur)for(int u=0;u<n;u++){
            int ring[17],d=pop(g.a[u]),v=first(g.a[u]),p=first(g.a[u]&g.a[v]);
            for(int i=0;i<d;i++){
                ring[i]=v;int q=first((g.a[u]&g.a[v])^bit(p));p=v;v=q;
            }
            assert(v==ring[0]);
            for(int i=0;i<d;i++)for(int j=i+2;j<d;j++){
                if(i==0 && j==d-1)continue;
                G h=g;edge(h,n,u);edge(h,n,ring[i]);edge(h,n,ring[j]);
                for(int s=i+1;s<j;s++){del(h,u,ring[s]);edge(h,n,ring[s]);}
                if(seen.emplace(canon(h,n+1)).second){
                    if(n==16)dual(h,out);else next.push_back(h);
                }
            }
        }
        cout<<"triangulation order "<<n+1<<": "<<seen.size()<<endl;
        cur.swap(next);
    }
    out.close();assert(out);
}
unsigned char adj[30][3],masks[56],ans[30];
L comp[56],dom[30];int budget;
bool dfs(U todo){
    if(!todo)return true;
    if(budget--<=0)return false;
    int best=57,v=-1;
    for(U t=todo;t;t&=t-1){
        int i=first(t),h=pc(dom[i]);if(h<best){best=h;v=i;if(h<=1)break;}
    }
    if(!best)return false;
    U rest=todo^bit(v);
    int nb[3],nn=0;
    for(int w:adj[v])if(rest&bit(w))nb[nn++]=w;
    L avail=dom[v],save[3];for(int j=0;j<nn;j++)save[j]=dom[nb[j]];
    int choice=__builtin_ctzll(avail),score=-1;
    if(best>1)for(L t=avail;t;t&=t-1){
        int k=__builtin_ctzll(t),s=0,lo=57;
        for(int j=0;j<nn;j++){int z=pc(comp[k]&save[j]);lo=min(lo,z);s+=z;}
        if(!lo)continue;
        s+=64*lo;if(s>score){score=s;choice=k;}
    }
    while(avail && budget>=0){
        int k=choice;avail^=L(1)<<k;
        bool ok=true;
        for(int j=0;j<nn;j++)if(!(dom[nb[j]]=save[j]&comp[k]))ok=false;
        ans[v]=masks[k];
        if(ok && dfs(rest))return true;
        for(int j=0;j<nn;j++)dom[nb[j]]=save[j];
        if(avail)choice=__builtin_ctzll(avail);
    }
    return false;
}
void scan(int cap,int seconds){
    int m=0,id[256];
    for(int x=0;x<256;x++)if(pop(x)==3){masks[m]=x;id[x]=m++;}
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(!(masks[i]&masks[j]))comp[i]|=L(1)<<j;
    ifstream in("duals.bin",ios::binary|ios::ate);long long bytes=in.tellg();
    assert(bytes>=0 && bytes%90==0);
    ifstream old("covers.bin",ios::binary|ios::ate);
    long long done=old?static_cast<long long>(old.tellg()):0;old.close();
    assert(done%30==0);done/=30;in.seekg(done*90);
    ofstream out("covers.bin",ios::binary|ios::app);
    auto t0=Clock::now();int good=0,miss=0;
    while(done<bytes/90){
        if(chrono::duration<double>(Clock::now()-t0).count()>=seconds)break;
        in.read(reinterpret_cast<char*>(adj),90);assert(in);
        U a[30]={};
        for(int i=0;i<30;i++){
            for(int j:adj[i]){assert(j<30 && j!=i);a[i]|=bit(j);}
            assert(pop(a[i])==3);
        }
        for(int i=0;i<30;i++)for(int j:adj[i])assert((a[j]&bit(i)) && !(a[i]&a[j]));
        fill(dom,dom+30,(L(1)<<56)-1);
        dom[0]=L(1)<<id[7];dom[adj[0][0]]=L(1)<<id[56];
        budget=cap;
        if(dfs((U(1)<<30)-1)){
            for(int i=0;i<30;i++){
                assert(pop(ans[i])==3);for(int j:adj[i])assert(!(ans[i]&ans[j]));
            }
            good++;
        }else{memset(ans,0,30);miss++;}
        out.write(reinterpret_cast<char*>(ans),30);done++;
    }
    out.close();assert(out);
    cout<<"30-vertex classes: "<<bytes/90<<"; cumulative attempted: "<<done
        <<"; this pass verified eight-row covers: "<<good<<"; this pass unresolved: "<<miss<<endl;
}
int main(int argc,char** argv){
    if(string(argv[1])=="gen")generate();
    else scan(atoi(argv[2]),atoi(argv[3]));
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
plantri = shutil.which("plantri")
if cc:
    exe = str(work / "ht30")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True, timeout=60)
if plantri:
    import numpy as np
    run = subprocess.run([plantri, "-c4", "-d", "17"], capture_output=True,
                         check=True, timeout=180)
    header = b">>planar_code<<"
    assert run.stdout.startswith(header)
    records = np.frombuffer(run.stdout, np.uint8, offset=len(header)).reshape(-1, 121)
    links = records[:, 1:].reshape(-1, 30, 4)
    assert np.all(records[:, 0] == 30) and np.all(links[:, :, 3] == 0)
    assert np.all((links[:, :, :3] >= 1) & (links[:, :, :3] <= 30))
    (links[:, :, :3] - 1).tofile(work / "duals.bin")
    print("plantri -c4 -d 17:", len(records), "classes", flush=True)
elif cc:
    subprocess.run([exe, "gen"], cwd=work, check=True,
                   timeout=max(1, 276 - (time.monotonic() - start)))
if cc:
    seconds = max(1, int(280 - (time.monotonic() - start)))
    subprocess.run([exe, "scan", "400", str(seconds)], cwd=work, check=True,
                   timeout=seconds + 5)
elif plantri:
    print("Dual census saved; use the Python SAT solver for the covers.")
else:
    # Certify one target class even on a Python-only installation.
    # The dual of the 15-gonal bipyramid is the 15-prism.
    cycle = [7, 56, 193, 14, 112] * 3
    assert all(x.bit_count() == 3 for x in cycle)
    assert all(not (cycle[i] & cycle[(i+1) % 15]) for i in range(15))
    prism = cycle + cycle[1:] + cycle[:1]
    assert all(not (prism[i] & prism[15+i]) for i in range(15))
    print("No native generator/compiler. Verified 15-prism masks:", prism)
```

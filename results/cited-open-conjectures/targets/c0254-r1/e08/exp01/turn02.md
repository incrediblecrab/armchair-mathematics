```python
import os, tempfile, subprocess, time
from pathlib import Path

d = Path(tempfile.mkdtemp(prefix="deletion18_", dir=".")).resolve()
print("work directory:", d, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using E=pair<int,int>;
using Edges=vector<E>;
constexpr int M=18;
struct Canon {
    int n,nb[M][3],deg[M]{},adj[M]{};
    string best;
    Canon(int N,const Edges& es):n(N) {
        for(auto [u,v]: es) {
            nb[u][deg[u]++]=v; nb[v][deg[v]++]=u;
            adj[u]|=1<<v; adj[v]|=1<<u;
        }
        for(int i=0;i<n;i++) assert(deg[i]==3);
    }
    void visit(array<int,M> c,int k) {
        for(;;) {
            int keys[M];
            for(int i=0;i<n;i++) {
                int a=c[nb[i][0]],b=c[nb[i][1]],d=c[nb[i][2]];
                if(a>b) swap(a,b); if(b>d) swap(b,d); if(a>b) swap(a,b);
                keys[i]=((((c[i]*32+a)*32+b)*32+d)*32+i);
            }
            sort(keys,keys+n);
            int last=-1,kk=0;
            for(int j=0;j<n;j++) {
                int val=keys[j]>>5;
                kk+=(val!=last); last=val;
                c[keys[j]&31]=kk-1;
            }
            if(k==kk) break;
            k=kk;
        }
        if(k==n) {
            string key(3*n,' ');
            for(int i=0;i<n;i++) {
                int j=3*c[i];
                for(int h=0;h<3;h++) key[j+h]=char(c[nb[i][h]]);
                sort(key.begin()+j,key.begin()+j+3);
            }
            if(best.empty()||key<best) best=key;
            return;
        }
        int sz[M]{},q=-1;
        for(int i=0;i<n;i++) sz[c[i]]++;
        for(int i=0;i<k;i++)
            if(sz[i]>1 && (q<0||sz[i]<sz[q])) q=i;
        for(int i=0;i<n;i++) if(c[i]==q) {
            auto f=c; f[i]=k; visit(f,k+1);
        }
    }
    string key() {
        uint64_t z[M]; array<int,M> c{};
        for(int i=0;i<n;i++) {
            int s=1<<i, seen=s;
            uint64_t t=((adj[i]>>i)&1)*4+__builtin_popcount(adj[i]);
            for(int j=0;j<7;j++) {
                int u=0;
                for(int h=s;h;h&=h-1) u|=adj[__builtin_ctz(h)];
                s=u&~seen; seen|=s;
                t=t*32+__builtin_popcount(s);
            }
            z[i]=t*32+i;
        }
        sort(z,z+n);
        int k=0;
        for(int j=0;j<n;j++) {
            k+=(j==0||(z[j]>>5)!=(z[j-1]>>5));
            c[z[j]&31]=k-1;
        }
        visit(c,k); return best;
    }
};
E norm(int a,int b) {return {min(a,b),max(a,b)};}
string path(const string& d,int n){return d+"/order"+to_string(n)+".txt";}
int main(int argc,char**argv) {
    string dir=argv[1]; int n=stoi(argv[2]), p=n-2;
    ifstream in(path(dir,p)); assert(in.good());
    ofstream out(path(dir,n)); assert(out.good());
    unordered_set<string> seen;
    long long attempts=0, flattempts=0, simple=0, loopless=0;
    auto save=[&](Edges& h,int type) {
        int mult[M][M]{},loops=0,extra=0;
        for(auto &e:h) {
            e=norm(e.first,e.second);
            auto [u,v]=e;
            loops+=(u==v); extra+=(mult[u][v]++!=0);
        }
        // Three inverse reductions, in priority order: loop, double, simple.
        if((type==1&&loops)||(type==2&&(loops||extra)))return;
        if(n==16&&(loops||extra>2))return;
        if(n==18&&(loops||extra))return;
        attempts++; flattempts+=!loops&&!extra;
        string key=Canon(n,h).key();
        if(!seen.insert(key).second)return;
        simple+=!loops&&!extra; loopless+=!loops;
        sort(h.begin(),h.end());
        for(auto [u,v]:h)out<<u<<" "<<v<<" ";
        out<<"\n";
    };
    int x,y,parents=0;
    while(in>>x>>y) {
        int m=3*p/2;
        Edges e={{x,y}};
        for(int j=1;j<m;j++){in>>x>>y; e.emplace_back(x,y);}
        parents++;
        for(int i=0;i<m;i++) {
            auto [a,b]=e[i];
            if(n!=18) {
                if(n!=16) {
                    Edges h=e; h[i]={a,p}; h.emplace_back(b,p);
                    h.emplace_back(p,p+1); h.emplace_back(p+1,p+1); save(h,0);
                }
                Edges h=e; h[i]={a,p}; h.emplace_back(b,p+1);
                h.emplace_back(p,p+1); h.emplace_back(p,p+1); save(h,1);
            }
            if(a==b)continue;
            for(int j=0;j<i;j++) {
                auto [s,t]=e[j]; if(s==t)continue;
                Edges h=e; h[i]={a,p};h[j]={s,p+1};
                h.emplace_back(p,b);h.emplace_back(p+1,t);
                h.emplace_back(p,p+1);save(h,2);
            }
        }
    }
    cout<<"n "<<n<<" parents "<<parents<<" canonicalized "<<attempts
        <<" simple attempts "<<flattempts<<" unique "<<seen.size()
        <<" loopless "<<loopless<<" simple "<<simple<<endl;
}
'''
(d/"generate.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(d/"generate.cpp"),"-o",str(d/"generate")], check=True)
(d/"order2.txt").write_text("0 1 0 1 0 1\n0 0 0 1 1 1\n")
for n in range(4,17,2):
    t=time.monotonic()
    q=subprocess.run([str(d/"generate"),str(d),str(n)],check=True,text=True,capture_output=True)
    print(q.stdout.strip(), "seconds",round(time.monotonic()-t,2),flush=True)
```

```python
from pathlib import Path
import subprocess

# Generate irreducible spheres by splitting a vertex along two nonconsecutive
# points of its induced link cycle. Canonicalize over rooted oriented maps.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using G=array<unsigned,20>;
int lo(unsigned m){return __builtin_ctz(m);}
int pop(unsigned m){return __builtin_popcount(m);}
void link(G &g,int x,int y){g[x]|=1u<<y;g[y]|=1u<<x;}
void cut(G &g,int x,int y){g[x]^=1u<<y;g[y]^=1u<<x;}
string canon(const G &g,int n){
    int d[20],freq[20][20]={},xx[20][20];
    for(int u=0;u<n;++u)d[u]=pop(g[u]);
    for(int u=0;u<n;++u)for(unsigned b=g[u];b;b&=b-1){
        int v=lo(b);++freq[d[u]][d[v]];
        unsigned c=g[u]&g[v];assert(pop(c)==2);
        xx[u][v]=lo(c)^lo(c&(c-1));
    }
    int best=10000,du=-1,dv=-1;
    for(int i=4;i<n;++i)for(int j=4;j<n;++j)
        if(freq[i][j] && freq[i][j]<best)best=freq[i][j],du=i,dv=j;
    string key;
    for(int a=0;a<n;++a)if(d[a]==du)for(unsigned b=g[a];b;b&=b-1){
        int h=lo(b);if(d[h]!=dv)continue;
        for(unsigned cc=g[a]&g[h];cc;cc&=cc-1){
            int id[20]={},q[20],start[20],prev[20],end=1;
            id[a]=1;q[0]=a;start[a]=h;prev[a]=lo(cc);
            string s;s.reserve(7*n);
            for(int j=0;j<end;++j){
                int u=q[j],v=start[u],p=prev[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;start[v]=u;prev[v]=xx[u][v]^p;
                    }
                    s.push_back(char(id[v]));int w=xx[u][v]^p;p=v;v=w;
                }while(v!=start[u]);
                s.push_back(0);
            }
            assert(end==n);
            if(key.empty() || s<key)key=move(s);
        }
    }
    return key;
}
void save(const vector<G>& gs,int n){
    ofstream f("irreducible"+to_string(n)+".txt");
    for(auto &g:gs)for(int i=0;i<n;++i)f<<g[i]<<(i+1==n?'\n':' ');
}
int main(int argc,char**argv){
    int end=argc>1?stoi(argv[1]):16;
    G seed{};for(int i=0;i<4;++i){link(seed,i,(i+1)%4);link(seed,i,4);link(seed,i,5);}
    vector<G> gs{seed};
    for(int n=6;n<end;++n){
        unordered_set<string> seen;vector<G> next;long long splits=0;
        for(const G &g:gs)for(int u=0;u<n;++u){
            int arr[20],k=0,v=lo(g[u]),p=lo(g[v]&g[u]);
            do{
                arr[k++]=v;int w=lo((g[u]&g[v])&~(1u<<p));p=v;v=w;
            }while(v!=arr[0]);
            assert(k==pop(g[u]));
            for(int i=0;i<k;++i)for(int j=i+2;j<k;++j){
                if(i==0 && j==k-1)continue;
                G h=g;
                for(int l=i+1;l<j;++l){cut(h,u,arr[l]);link(h,n,arr[l]);}
                link(h,u,n);link(h,n,arr[i]);link(h,n,arr[j]);++splits;
                auto code=canon(h,n+1);
                if(seen.insert(move(code)).second)next.push_back(h);
            }
        }
        gs.swap(next);save(gs,n+1);
        cout<<n+1<<" split attempts "<<splits<<" distinct "<<gs.size()<<endl;
    }
}
'''
Path("splitcores.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-std=c++17", "splitcores.cpp", "-o", "splitcores"], check=True)
subprocess.run(["./splitcores", "16"], check=True)
print("Previous helper persisted:", Path("flipstudy.py").exists())
```

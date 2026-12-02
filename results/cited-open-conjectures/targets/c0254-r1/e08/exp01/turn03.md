```python
from pathlib import Path
import subprocess, time

d = Path("deletion18_u_zfe7y9").resolve()
assert (d/"order16.txt").is_file() and (d/"generate").is_file(), d
t = time.monotonic()
subprocess.run([str(d/"generate"), str(d), "18"], check=True, timeout=220)
print("generation seconds", round(time.monotonic()-t, 2), flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
using namespace std;
constexpr int N=18, ALL=(1<<N)-1;
int adj[N], mate[N], tried;
int bit(int x){return 1<<x;}
int low(int m){return __builtin_ctz(m);}
bool even_cycles() {
    int unseen=ALL;
    while(unseen) {
        int start=low(unseen), v=start, prev=-1, len=0;
        do {
            assert(unseen&bit(v));
            unseen ^= bit(v); ++len;
            int choices=adj[v]&~bit(mate[v]);
            if(prev>=0) choices &= ~bit(prev);
            assert(choices);
            int next=low(choices); prev=v; v=next;
        } while(v!=start);
        if(len&1) return false;
    }
    return true;
}
bool factor(int free) {
    if(!free) {++tried; return even_cycles();}
    int best=-1, count=4;
    for(int s=free;s;s&=s-1) {
        int u=low(s), k=__builtin_popcount(adj[u]&free);
        if(k<count){best=u;count=k;if(!k) return false;}
    }
    for(int s=adj[best]&free;s;s&=s-1) {
        int v=low(s);
        mate[best]=v;mate[v]=best;
        if(factor(free^bit(best)^bit(v))) return true;
    }
    return false;
}
int reachable(int u) {
    int s=bit(u), todo=s;
    while(todo) {
        int v=low(todo);todo&=todo-1;
        int add=adj[v]&~s; todo|=add;s|=add;
    }
    return s;
}
int main(int argc,char**argv){
    string d=argv[1];
    ifstream in(d+"/order18.txt"); ofstream out(d+"/classII.txt");
    assert(in.good()&&out.good());
    map<int,int> bybridges;
    int total=0,passed=0,failed=0,noPM=0;
    long long exhausted=0;
    array<pair<int,int>,27> edges;
    while(in>>edges[0].first>>edges[0].second){
        for(int i=1;i<27;i++) {in>>edges[i].first>>edges[i].second;assert(in.good());}
        fill(adj,adj+N,0);
        for(auto [u,v]:edges){
            assert(0<=u&&u<v&&v<N&&!(adj[u]&bit(v)));
            adj[u]|=bit(v);adj[v]|=bit(u);
        }
        for(int a:adj) assert(__builtin_popcount(a)==3);
        assert(reachable(0)==ALL);
        ++total;tried=0;
        if(factor(ALL)){++passed;continue;}
        ++failed;noPM+=!tried;exhausted+=tried;
        int bridges=0;
        for(auto [u,v]:edges){
            adj[u]^=bit(v);adj[v]^=bit(u);
            bridges+=!(reachable(u)&bit(v));
            adj[u]|=bit(v);adj[v]|=bit(u);
            out<<u<<" "<<v<<" ";
        }
        out<<"\n";bybridges[bridges]++;
    }
    cout<<"connected simple cubic "<<total<<" even factor "<<passed
        <<" non-3-edge-colorable "<<failed<<" of which no perfect matching "<<noPM
        <<" perfect matchings exhausted on negatives "<<exhausted<<"\n";
    for(auto [b,k]:bybridges)cout<<"class II with "<<b<<" bridges: "<<k<<"\n";
    assert(total==41301&&total==passed+failed&&out.good());
}
'''
(d/"classify.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(d/"classify.cpp"),"-o",str(d/"classify")],check=True)
subprocess.run([str(d/"classify"),str(d)], check=True)
```

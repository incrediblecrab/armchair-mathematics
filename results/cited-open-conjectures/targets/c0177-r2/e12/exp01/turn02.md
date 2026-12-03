```python
from pathlib import Path
import subprocess, time
w=Path("/tmp/packing_lobes_r8hfg_ou")
w.mkdir(exist_ok=True)
(w/"gen.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,12>;
int n,p; Row adj,deg;
set<Row> seen;
long long leaves;
void bfs(int i,int len,Row order,int used,Row &best){
    if(i==len){
        if(len!=n)return;
        Row s{};
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)
            if(adj[order[a]]>>order[b]&1)s[a]|=1<<b;
        best=min(best,s);return;
    }
    int free=adj[order[i]]&~used;
    int start=len;
    for(int k=free;k;k&=k-1)order[len++]=__builtin_ctz(k);
    do{bfs(i+1,len,order,used|free,best);}
    while(next_permutation(order.begin()+start,order.begin()+len));
}
void emit(){
    ++leaves;Row best,order{};best.fill(1<<15);
    for(int v=0;v<p;v++){order[0]=v;bfs(0,1,order,1<<v,best);}
    if(best[0]==0)seen.insert(best);
}
void gen(int i,Row rem){
    if(i==n){emit();return;}
    // Within each consecutive cell the degrees and all processed adjacency bits agree.
    vector<pair<int,int>> cells;
    for(int j=i+1;j<n;){
        int k=j+1, mask=(1<<i)-1;
        while(k<n && deg[k]==deg[j] && (adj[j]&mask)==(adj[k]&mask))++k;
        cells.emplace_back(j,k);j=k;
    }
    auto choose=[&](auto &self,int c,int left)->void{
        if(c==(int)cells.size()){
            if(left)return;
            for(int j=i+1;j<n;j++)if(rem[j]>n-i-2)return;
            gen(i+1,rem);return;
        }
        auto [a,b]=cells[c];
        int mx=min(left,b-a);
        if(rem[a]==0)mx=0;
        for(int t=0;t<=mx;t++){
            self(self,c+1,left-t);
            if(t<mx){int v=a+t;--rem[v];adj[v]|=1<<i;adj[i]|=1<<v;}
        }
        for(int v=a;v<a+mx;v++){++rem[v];adj[v]^=1<<i;adj[i]^=1<<v;}
    };
    choose(choose,0,rem[i]);
}
int main(int argc,char **argv){
    ofstream out(argv[1]);
    for(n=3;n<=12;n++)for(p=1;p<=min(3,n);p++)if((3*n-p)%2==0){
        seen.clear();leaves=0;adj.fill(0);deg.fill(3);fill_n(deg.begin(),p,2);
        gen(0,deg);
        cout<<n<<" "<<p<<" "<<seen.size()<<" ("<<leaves<<" leaves)\n";
        for(auto s:seen){
            out<<n<<" "<<p;for(int i=0;i<n;i++)out<<" "<<s[i];out<<"\n";
        }
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3",str(w/"gen.cpp"),"-o",str(w/"gen")],check=True)
t=time.monotonic()
print(subprocess.check_output([str(w/"gen"),str(w/"blocks")],text=True,timeout=240))
print("seconds",round(time.monotonic()-t,2))
```


```python
from pathlib import Path
import subprocess, time
work = Path("/tmp/petersen-ports-mmbyfxm4")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,20>;
using Cells=vector<unsigned>;
int pc(unsigned a){return __builtin_popcount(a);}
int first(unsigned a){return __builtin_ctz(a);}
void link(G&g,int a,int b){assert(a!=b && !(g[a]>>b&1));g[a]|=1u<<b;g[b]|=1u<<a;}
void cut(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string g6(const G&g,const vector<int>&v){
    string s(1,char(63+v.size()));int z=0,k=0;
    for(int j=1;j<(int)v.size();j++)for(int i=0;i<j;i++){
        z=2*z+((g[v[j]]>>v[i])&1);if(++k==6){s+=char(63+z);z=k=0;}
    }
    if(k)s+=char(63+(z<<(6-k)));return s;
}
G decode(string s){
    G g{};int n=s[0]-63,k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if((s[1+k/6]-63)>>(5-k%6)&1)link(g,i,j);
    return g;
}
string visit(const G&g,Cells p){
    for(size_t j=0;j<p.size();j++){
        unsigned splitter=p[j]; bool split=false; Cells q;
        for(auto c:p){
            if(!(c&(c-1))){q.push_back(c);continue;}
            unsigned groups[4]={};
            for(unsigned z=c;z;z&=z-1){int i=first(z);groups[pc(g[i]&splitter)]|=1u<<i;}
            int k=0;
            for(unsigned b:groups)if(b){q.push_back(b);k++;}
            split|=k>1;
        }
        if(split){p.swap(q);j=size_t(-1);}
    }
    int b=-1;
    for(int i=0;i<(int)p.size();i++)if(pc(p[i])>1 && (b<0 || pc(p[i])<pc(p[b])))b=i;
    if(b<0){vector<int> v;for(auto a:p)v.push_back(first(a));return g6(g,v);}
    string best;
    unsigned twins=0;
    for(unsigned z=p[b];z;z&=z-1){
        unsigned a=z&-z;int v=first(a);bool skip=false;
        for(unsigned t=twins;t;t&=t-1){int u=first(t);if(!((g[u]^g[v])&~(a|(1u<<u)))){skip=true;break;}}
        if(skip)continue;
        twins|=a;auto q=p;q[b]^=a;q.insert(q.begin()+b,a);
        string s=visit(g,q);if(best.empty()||s<best)best=s;
    }
    return best;
}
string canon(const G&g,int n){
    map<array<int,6>,unsigned> groups;
    for(int i=0;i<n;i++){
        unsigned seen=1u<<i,layer=seen;array<int,6> key{};
        for(int r=0;r<3;r++){
            unsigned next=0;for(unsigned z=layer;z;z&=z-1)next|=g[first(z)];
            layer=next&~seen;seen|=layer;int e=0;
            for(unsigned z=layer;z;z&=z-1)e+=pc(g[first(z)]&layer);
            key[2*r]=pc(layer);key[2*r+1]=e;
        }
        groups[key]|=1u<<i;
    }
    Cells p;for(auto kv:groups)p.push_back(kv.second);
    return visit(g,p);
}
int main(){
    vector<set<string>> base(17);G k4{};
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)link(k4,i,j);
    base[4].insert(canon(k4,4));
    for(int n=4;n<=16;n+=2){
        ofstream f("cubic"+to_string(n)+".g6");for(auto s:base[n])f<<s<<"\n";f.close();
        cout<<"order "<<n<<" connected cubic bases "<<base[n].size()<<endl;
        if(n==16)break;
        for(auto s:base[n]){
            G g=decode(s);vector<pair<int,int>> edges;
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)edges.emplace_back(i,j);
            auto add=[&](G h,int m){base[m].insert(canon(h,m));};
            for(int i=0;i<(int)edges.size();i++){
                auto [a,b]=edges[i];
                for(int j=0;j<i;j++){
                    auto [c,d]=edges[j];G h=g;
                    cut(h,a,b);cut(h,c,d);link(h,a,n);link(h,b,n);link(h,c,n+1);link(h,d,n+1);link(h,n,n+1);
                    add(h,n+2);
                }
                if(n+4<=16){
                    G h=g;cut(h,a,b);link(h,a,n);link(h,b,n+1);
                    for(int t=n;t<n+2;t++){link(h,t,n+2);link(h,t,n+3);}
                    link(h,n+2,n+3);add(h,n+4);
                }
                if(n+6<=16){
                    // Subdivide this edge and bridge to a once-subdivided K4.
                    G h=g;cut(h,a,b);link(h,a,n);link(h,b,n);link(h,n,n+1);
                    link(h,n+1,n+2);link(h,n+1,n+3);
                    for(int x=n+2;x<n+6;x++)for(int y=n+2;y<x;y++)
                        if(x!=n+3||y!=n+2)link(h,x,y);
                    add(h,n+6);
                }
            }
        }
    }
}
'''
(work/"census.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","census.cpp","-o","census"],cwd=work,check=True)
t=time.monotonic()
print(subprocess.run(["./census"],cwd=work,stdout=subprocess.PIPE,text=True,check=True,timeout=265).stdout)
print("generation seconds",round(time.monotonic()-t,2))
```

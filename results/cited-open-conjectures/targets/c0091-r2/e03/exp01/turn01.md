```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="k5_fourports_")).resolve()
print("Workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
using A=array<int,20>;
int n;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void toggle(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
bool connected(const G& g){
    unsigned seen=1,todo=1;
    while(todo){int u=lo(todo);todo&=todo-1;unsigned t=g[u]&~seen;seen|=t;todo|=t;}
    return pc(seen)==n;
}
string encode(const G& g,const A& ord){
    string s(1,char(63+n)); int w=0,t=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        w=2*w+((g[ord[i]]>>ord[j])&1u);
        if(++t==6){s+=char(63+w);w=t=0;}
    }
    if(t)s+=char(63+(w<<(6-t)));
    return s;
}
G decode(const string& s){
    G g{};int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if(((s[1+k/6]-63)>>(5-k%6))&1)toggle(g,i,j);
    return g;
}
void canon_rec(const G& g,A c,int nc,string& best){
    A ord{};
    for(int i=0;i<n;i++)ord[i]=i;
    while(nc<n){
        array<uint64_t,16> key{};
        for(int i=0;i<n;i++){
            key[i]=uint64_t(c[i])<<40;
            for(unsigned t=g[i];t;t&=t-1)key[i]+=uint64_t(1)<<(2*c[lo(t)]);
        }
        sort(ord.begin(),ord.begin()+n,[&](int a,int b){return key[a]<key[b];});
        int last=0;c[ord[0]]=0;
        for(int j=1;j<n;j++){last+=key[ord[j]]!=key[ord[j-1]];c[ord[j]]=last;}
        if(last+1==nc)break;
        nc=last+1;
    }
    if(nc==n){
        for(int i=0;i<n;i++)ord[c[i]]=i;
        string s=encode(g,ord);if(best.empty()||s<best)best=s;
        return;
    }
    A size{};for(int i=0;i<n;i++)size[c[i]]++;
    int s=-1;
    for(int i=0;i<nc;i++)if(size[i]>1&&(s<0||size[i]<size[s]))s=i;
    unsigned tried=0;
    for(int i=0;i<n;i++)if(c[i]==s){
        bool twin=false;
        for(unsigned t=tried;t;t&=t-1){
            int j=lo(t);
            if(!((g[i]^g[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}
        }
        if(twin)continue;
        tried|=1u<<i;A d=c;
        for(int j=0;j<n;j++)d[j]+=(c[j]>s||(c[j]==s&&j!=i));
        canon_rec(g,d,nc+1,best);
    }
}
string canon(const G& g){string s;canon_rec(g,A{},1,s);return s;}
using Edge=array<int,2>;
vector<Edge> edges(const G& g){
    vector<Edge> e;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if((g[a]>>b)&1)e.push_back({a,b});
    return e;
}
struct CSP{
    int m;
    vector<Edge> es;
    vector<array<int,3>> triples;
    static int unequal_support(int a,int b){return !b?0:((b&(b-1))?a:(a&~b));}
    bool solve(A& d){
        for(;;){
            bool changed=false;
            for(auto [u,v]:es){
                int a=unequal_support(d[u],d[v]),b=unequal_support(d[v],d[u]);
                if(!a||!b)return false;
                changed|=(a!=d[u]||b!=d[v]);d[u]=a;d[v]=b;
            }
            for(auto q:triples){
                int a[3]={d[q[0]],d[q[1]],d[q[2]]},s[3]={};
                for(int i=0;i<3;i++){
                    int j=(i+1)%3,k=(i+2)%3,e=a[j]&a[k];
                    int p=unequal_support(e,a[i]);
                    s[j]|=p;s[k]|=p;s[i]|=unequal_support(a[i],e);
                }
                for(int i=0;i<3;i++){
                    if(!s[i])return false;
                    changed|=s[i]!=d[q[i]];d[q[i]]=s[i];
                }
            }
            if(!changed)break;
        }
        int v=-1;
        for(int i=0;i<m;i++)if(pc(d[i])>1&&(v<0||pc(d[i])<pc(d[v])))v=i;
        if(v<0)return true;
        for(unsigned t=d[v];t;t&=t-1){
            A e=d;e[v]=t&-t;if(solve(e)){d=e;return true;}
        }
        return false;
    }
};
string five(const G& g){
    CSP f;f.m=n+4;f.es=edges(g);A d{};d.fill(31);int p=0;
    for(int i=0;i<n;i++){
        array<int,3> q{};int j=0;
        for(unsigned t=g[i];t;t&=t-1)q[j++]=lo(t);
        if(j==2){q[j++]=n+p;d[i]=1;d[n+p]=1<<(p+1);f.es.push_back({i,n+p});p++;}
        assert(j==3);f.triples.push_back(q);
    }
    assert(p==4);if(!f.solve(d))return "";
    string out;for(int i=0;i<n;i++)out+=char('0'+lo(d[i]));return out;
}
int main(){
    ofstream seeds("seeds.g6"), raw("independent_cuts.g6"), good("eligible.txt");
    for(n=4;n<=14;n+=2){
        G first{};for(int i=0;i<n;i++)toggle(first,i,(i+1)%n);
        for(int i=0;i<n/2;i++)toggle(first,i,i+n/2);
        vector<string> todo{canon(first)};set<string> seen{todo[0]},gad;
        for(size_t h=0;h<todo.size();h++){
            G g=decode(todo[h]);seeds<<todo[h]<<'\n';auto ed=edges(g);
            for(size_t i=0;i<ed.size();i++)for(size_t j=0;j<i;j++){
                auto [a,b]=ed[i];auto [c,d]=ed[j];
                if(a==c||a==d||b==c||b==d)continue;
                G cut=g;toggle(cut,a,b);toggle(cut,c,d);
                unsigned ports=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
                if(!((cut[a]|cut[b]|cut[c]|cut[d])&ports)&&connected(cut))
                    gad.insert(canon(cut));
                for(int flip=0;flip<2;flip++,swap(c,d)){
                    if(((cut[a]>>c)&1)||((cut[b]>>d)&1))continue;
                    G sw=cut;toggle(sw,a,c);toggle(sw,b,d);
                    if(!connected(sw))continue;
                    string s=canon(sw);if(seen.insert(s).second)todo.push_back(s);
                }
            }
        }
        int keep=0;
        for(const string& s:gad){
            raw<<s<<'\n';string w=five(decode(s));
            if(!w.empty()){good<<s<<' '<<w<<'\n';keep++;}
        }
        cout<<"n="<<n<<" cubic="<<todo.size()<<" independent_connected_cuts="<<gad.size()
            <<" five_witnesses="<<keep<<endl;
    }
}
'''
(work / "census.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No native compiler; use a Python census generator next."
subprocess.run([cc, "-O3", "-std=c++17", "census.cpp", "-o", "census"], cwd=work, check=True)
subprocess.run([str(work / "census")], cwd=work, check=True, timeout=250)

counts = Counter(line[0]-63 for line in (work/"seeds.g6").read_bytes().splitlines())
assert [counts[n] for n in range(4,15,2)] == [1,2,5,19,85,509], counts
verified = Counter()
for line in (work/"eligible.txt").read_bytes().splitlines():
    s, word = line.split()
    g = nx.from_graph6_bytes(s)
    c = [x-48 for x in word]
    p = sorted(v for v in g if g.degree(v)==2)
    assert len(p)==4 and all(c[v]==0 for v in p)
    assert all(c[u]!=c[v] for u,v in g.edges)
    for v in g:
        colors = {c[u] for u in g[v]}
        if v in p:
            colors.add(1+p.index(v))
        assert len(colors)==2
    verified[len(g)] += 1
print("Independently verified five-witness counts:", sorted(verified.items()))
```

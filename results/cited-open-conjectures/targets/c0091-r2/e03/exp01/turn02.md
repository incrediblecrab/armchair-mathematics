```python
from pathlib import Path
from collections import Counter
from itertools import product
import shutil, subprocess
import networkx as nx

work = Path("/tmp/k5_fourports_rd0dvkfm")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Bits=array<uint64_t,4>;
using Quad=array<int,4>;
unsigned adj[16], earlier[16];
vector<array<int,2>> pairsAt[16];
vector<array<int,3>> triples;
int n,ord[16],col[16],pos[16],port[4],pn[4][2],fixedP;
Bits products[65536],rel[256],fullRow;
vector<int> pwords;
vector<array<int,2>> patterns;
int low(unsigned a){return __builtin_ctz(a);}
int pop(unsigned a){return __builtin_popcount(a);}
Quad unpack(int w){
    Quad a{};for(int j=3;j>=0;j--){a[j]=w%4;w/=4;}return a;
}
void init(){
    for(int p=0;p<256;p++){
        auto a=unpack(p);int high=-1;bool ok=true;
        for(int x:a){if(x>high+1)ok=false;high=max(high,x);}
        if(!ok)continue;
        pwords.push_back(p);
        for(int e=0;e<256;e++){
            auto b=unpack(e);int h=high;bool valid=true;
            for(int j=0;j<4;j++){if(b[j]==a[j]||b[j]>h+1)valid=false;h=max(h,b[j]);}
            if(valid)patterns.push_back({p,e});
        }
    }
    assert(patterns.size()==868&&pwords.size()==15);
    for(int m=0;m<65536;m++){
        bool valid=true;for(int j=0;j<4;j++)if(pop((m>>(4*j))&15)!=2)valid=false;
        if(!valid)continue;
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(!(m&(1<<(4*j+b[j]))))ok=false;
            if(ok)products[m][e/64]|=uint64_t(1)<<(e%64);
        }
    }
}
void prepare(const string& s){
    n=s[0]-63;fill(adj,adj+16,0u);
    int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1){
        adj[i]|=1u<<j;adj[j]|=1u<<i;
    }
    int t=0;triples.clear();
    for(int i=0;i<n;i++){
        unsigned a=adj[i];int x=low(a);a&=a-1;int y=low(a);a&=a-1;
        if(!a){port[t]=i;pn[t][0]=x;pn[t][1]=y;t++;}
        else triples.push_back({x,y,low(a)});
    }
    assert(t==4);unsigned used=0;
    for(int d=0;d<n;d++){
        int v=-1;
        if(d<4)v=port[d];
        else{
            int best=-1;
            for(int u=0;u<n;u++)if(!(used>>u&1)){
                int score=8*pop(adj[u]&used);
                for(auto q:triples)if(u==q[0]||u==q[1]||u==q[2]){
                    int done=pop(used&((1u<<q[0])|(1u<<q[1])|(1u<<q[2])));
                    score+=done==2?10:done;
                }
                if(score>best){best=score;v=u;}
            }
        }
        ord[d]=v;pos[v]=d;earlier[d]=adj[v]&used;used|=1u<<v;pairsAt[d].clear();
    }
    for(auto q:triples){
        sort(q.begin(),q.end(),[](int a,int b){return pos[a]<pos[b];});
        pairsAt[pos[q[2]]].push_back({q[0],q[1]});
    }
}
bool enumerate(int d){
    if(d==n){
        int m=0;
        for(int j=0;j<4;j++){
            int a=col[pn[j][0]],b=col[pn[j][1]],p=col[port[j]];
            int mask=a==b?(15&~(a|p)):(a|b);
            m|=mask<<(4*j);
        }
        Bits& r=rel[fixedP];
        for(int j=0;j<4;j++)r[j]|=products[m][j];
        return r==fullRow;
    }
    int v=ord[d],dom=d<4?col[v]:15;
    for(unsigned t=earlier[d];t;t&=t-1)dom&=~col[low(t)];
    for(auto q:pairsAt[d]){
        int a=col[q[0]],b=col[q[1]];
        dom&=a==b?~a:(a|b);
    }
    for(;dom;dom&=dom-1){
        col[v]=dom&-dom;
        if(enumerate(d+1))return true;
    }
    return false;
}
string compute(const string& s){
    prepare(s);fill(rel,rel+256,Bits{});
    for(int p:pwords){
        fixedP=p;auto a=unpack(p);
        for(int j=0;j<4;j++)col[port[j]]=1<<a[j];
        fullRow={};
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(a[j]==b[j])ok=false;
            if(ok)fullRow[e/64]|=uint64_t(1)<<(e%64);
        }
        enumerate(0);
    }
    string out((patterns.size()+3)/4,'0');
    for(int k=0;k<(int)patterns.size();k++){
        auto [p,e]=patterns[k];
        if((rel[p][e/64]>>(e%64))&1){
            int at=int(out.size())-1-k/4;char ch=out[at];
            int x=ch<='9'?ch-'0':ch-'a'+10;
            out[at]="0123456789abcdef"[x|(1<<(k%4))];
        }
    }
    return out;
}
int main(){
    init();ifstream in("eligible.txt");ofstream out("relations.txt");
    string s,w;int done=0;
    while(in>>s>>w){out<<s<<' '<<compute(s)<<'\n';done++;}
    cout<<"Computed "<<done<<" exact relations on "<<patterns.size()<<" boundary orbits."<<endl;
}
'''
(work/"relations.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
subprocess.run([cc,"-O3","-std=c++17","relations.cpp","-o","relations"],cwd=work,check=True)
subprocess.run([str(work/"relations")],cwd=work,check=True,timeout=235)
def canonword(w):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in w)
patterns=[w for w in product(range(4),repeat=8)
          if all(w[j]!=w[4+j] for j in range(4)) and canonword(w)==w]
assert len(patterns)==868
index={w:i for i,w in enumerate(patterns)}
rows=[(s,int(h,16)) for s,h in (l.split() for l in (work/"relations.txt").read_bytes().splitlines())]
assert len(rows)==8308
for s,r in rows:
    if s[0]-63!=8: continue
    g=nx.from_graph6_bytes(s); p=sorted(u for u in g if g.degree(u)==2)
    found=set()
    for c in product(range(4),repeat=8):
        if canonword(c)!=c or any(c[u]==c[v] for u,v in g.edges): continue
        if any(len({c[v] for v in g[u]})!=2 for u in g if u not in p): continue
        choices=[[x for x in range(4) if x!=c[u] and len({x,*(c[v] for v in g[u])})==2] for u in p]
        for e in product(*choices):
            found.add(index[canonword(tuple(c[v] for v in p)+e)])
    assert r==sum(1<<i for i in found)
for n in (8,10,12,14):
    rr=[r for s,r in rows if s[0]-63==n]
    hist=Counter(r.bit_count() for r in rr)
    print(n,"gadgets",len(rr),"distinct ordered relations",len(set(rr)),
          "min/max sizes",(min(hist),max(hist)),"smallest size frequencies",sorted(hist.items())[:8])
common=(1<<868)-1
for _,r in rows: common &= r
print("Common states in current port orders:",common.bit_count(),
      "examples",["".join(map(str,w)) for i,w in enumerate(patterns) if common>>i&1][:20])
print("Smallest gadgets by relation size:",[(s.decode(),r.bit_count()) for s,r in sorted(rows,key=lambda t:t[1].bit_count())[:12]])
```

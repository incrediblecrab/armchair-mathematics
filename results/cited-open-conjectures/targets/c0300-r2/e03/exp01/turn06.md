```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import combinations
import subprocess
import networkx as nx
from pysat.solvers import Solver

# Cutting a bridge leaves a connected lobe with one degree-two vertex (0)
# and every other vertex cubic. Generate these directly, including lobes
# whose degree-two vertex lies in a triangle.
source = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=vector<unsigned>;
int n;
unsigned adj[16],all;
set<string> seen;
int pc(unsigned a){return __builtin_popcount(a);}
int bit(unsigned a){return __builtin_ctz(a);}
void refine(P& p){
    for(;;){
        P q;
        for(unsigned cell:p){
            vector<pair<uint64_t,int>> z;
            for(unsigned s=cell;s;s&=s-1){
                int v=bit(s);uint64_t t=0;
                for(unsigned c:p)t=4*t+pc(c&adj[v]);
                z.push_back({t,v});
            }
            sort(z.begin(),z.end());
            for(int i=0;i<int(z.size());){
                int j=i;unsigned c=0;
                while(j<int(z.size())&&z[j].first==z[i].first)c|=1u<<z[j++].second;
                q.push_back(c);i=j;
            }
        }
        if(q.size()==p.size())return;
        p.swap(q);
    }
}
string canon(P p){
    refine(p);
    int k=-1;
    for(int i=0;i<int(p.size());i++)if(pc(p[i])>1&&(k<0||pc(p[i])<pc(p[k])))k=i;
    if(k<0){
        string out;unsigned b=0;int t=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            b=2*b+bool(adj[bit(p[i])]&p[j]);
            if(++t==6){out+=char(63+b);b=t=0;}
        }
        if(t)out+=char(63+(b<<(6-t)));return out;
    }
    string best;
    for(unsigned s=p[k];s;s&=s-1){
        unsigned x=s&-s;P q=p;q[k]=x;q.insert(q.begin()+k+1,p[k]^x);
        string c=canon(q);if(best.empty()||c<best)best=move(c);
    }
    return best;
}
void emit(){
    int nt=0,best=0;
    for(int i=0;i<n;i++)for(unsigned s=adj[i]>>(i+1);s;s&=s-1){
        int k=pc(adj[i]&adj[i+1+bit(s)]);nt+=k;best=max(best,k);
    }
    assert(nt%3==0);
    if(best!=nt/3)return;
    string code=canon({1u,all^1u});
    if(seen.insert(code).second){
        cout<<n;for(int i=0;i<n;i++)cout<<" "<<adj[i];cout<<"\n";
    }
}
void grow(int i,int introduced);
void choose(int i,int introduced,unsigned candidates,int need){
    if(need<=n-introduced){
        unsigned newbits=((1u<<need)-1)<<introduced;
        adj[i]|=newbits;
        for(int h=introduced;h<introduced+need;h++)adj[h]|=1u<<i;
        grow(i+1,introduced+need);
        adj[i]^=newbits;
        for(int h=introduced;h<introduced+need;h++)adj[h]^=1u<<i;
    }
    if(!need)return;
    while(candidates){
        unsigned w=candidates&-candidates;candidates^=w;
        int j=bit(w);adj[i]|=w;adj[j]|=1u<<i;
        choose(i,introduced,candidates,need-1);
        adj[i]^=w;adj[j]^=1u<<i;
    }
}
void grow(int i,int introduced){
    if(i==n){emit();return;}
    if(i==introduced)return; // Only connected lobes are needed.
    unsigned available=0;
    for(int j=i+1;j<introduced;j++)
        if(pc(adj[j])<3&&!(adj[i]&(1u<<j)))available|=1u<<j;
    choose(i,introduced,available,3-(i==0)-pc(adj[i]));
}
int main(){
    for(n=3;n<=13;n+=2){
        all=(1u<<n)-1;seen.clear();grow(0,1);
    }
}
'''

def tickets(n, edges, u, v=None, overlap=None):
    var = lambda a,c: 1+8*a+c
    with Solver(name="minicard") as s:
        for a in range(n):
            colors=[var(a,c) for c in range(8)]
            s.add_atmost(colors,3)
            s.add_atmost([-l for l in colors],5)
        for a,b in edges:
            for c in range(8):
                s.add_clause([-var(a,c),-var(b,c)])
        fixed={u:7}
        if v is not None:
            fixed[v]={1:25,2:11}[overlap]
        assumptions=[var(a,c) if (m>>c)&1 else -var(a,c)
                     for a,m in fixed.items() for c in range(8)]
        if not s.solve(assumptions=assumptions):
            return None
        pos=set(s.get_model())
        T=[sum(1<<a for a in range(n) if var(a,c) in pos) for c in range(8)]
    assert all(sum((m>>a)&1 for m in T)==3 for a in range(n))
    assert all(not ((m>>a)&(m>>b)&1) for m in T for a,b in edges)
    if v is not None:
        assert sum((m>>u)&(m>>v)&1 for m in T)==overlap
    return T

with TemporaryDirectory(prefix="ht-lobes-",dir=".") as name:
    p=Path(name).resolve()
    (p/"gen.cpp").write_text(source)
    subprocess.run(["c++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=p,check=True,timeout=30)
    raw=subprocess.check_output(["./gen"],cwd=p,text=True,timeout=130).splitlines()

counts=Counter()
pending=[]
example=False
for row in raw:
    n,*adj=map(int,row.split())
    E=tuple((a,b) for a in range(n) for b in range(a+1,n) if (adj[a]>>b)&1)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    assert nx.is_connected(G) and all(G.degree(a)==3-(a==0) for a in G)
    if not nx.check_planarity(G)[0]:
        continue
    counts[n,"planar eligible lobes"]+=1
    nt=sum(nx.triangles(G).values())//3
    if not nt:
        counts[n,"intact triangle-free"]+=1
        T=tickets(n,E,0)
        if T is None:
            pending.append((n,adj,"intact"))
        else:
            counts[n,"intact certified"]+=1
    for u,v in E:
        if (adj[u]&adj[v]).bit_count()!=nt:
            continue
        H=tuple(e for e in E if e!=(u,v))
        counts[n,"marked deletions"]+=1
        for x in (1,2):
            T=tickets(n,H,u,v,x)
            if T is not None:
                counts[n,f"x={x}/8"]+=1
                if x==2 and not example:
                    print("Marked lobe: intact adjacency masks",adj,"bridge root",0,
                          "deleted",(u,v),"tickets",list(map(hex,T)),flush=True)
                    example=True
                break
        else:
            pending.append((n,adj,(u,v)))
for n in range(3,14,2):
    print("lobe n",n,{k:v for (m,k),v in counts.items() if m==n},flush=True)
print("Unresolved:",len(pending),pending[:20],flush=True)
```

```python
from itertools import combinations, product
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, subprocess, shutil
import numpy as np
import networkx as nx

def tri(a,b,c):
    return 2*max(a,b,c) <= a+b+c <= 9
E = list(combinations(range(4),2))
def eligible(q):
    a,b,c,d,e,f=q
    return tri(a,b,d) and tri(a,c,e) and tri(b,c,f) and tri(d,e,f)
Q=[q for q in product(range(1,5),repeat=6) if eligible(q)]
S=list(product(range(1,5),repeat=4))
T=[x for x in range(128) if x.bit_count()==3]
def key(r):
    return tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(r)) for j in range(7)))
def d(a,b):
    return 3-(a&b).bit_count()
rows={}
for a in [next(t for t in T if d(7,t)==v) for v in range(4)]:
    for b,c in product(T,repeat=2):
        r=(7,a,b,c)
        rows.setdefault(key(r),r)
R=list(rows.values())
D=np.array([[d(r[i],r[j]) for i,j in E] for r in R])
ds=np.array([[[d(x,t) for x in r] for t in T] for r in R],dtype=np.int8)
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
can=[bits(np.all((ds<=s)&(ds>=np.array(s)-1),axis=2).any(axis=1)) for s in S]
def minimal(vals):
    ant=[]
    for x in sorted(set(vals),key=int.bit_count):
        if not any((y&x)==y for y in ant):
            ant.append(x)
    return ant
J=[0,1,4,5]
rels={}
def rid(x):
    if x not in rels:
        rels[x]=len(rels)
    return rels[x]
data=[]
for q in Q:
    rim=bits(np.all((D[:,J]<=np.array(q)[J])&(D[:,J]>=np.array(q)[J]-1),axis=1))
    alt=minimal(rim&can[i] for i,s in enumerate(S)
                if all(tri(q[e],s[a],s[b]) for e,(a,b) in enumerate(E)))
    bot=rim
    for x in alt:
        bot &= x
    data.append((rid(bot),tuple(rid(x) for x in alt)))
print("minimal cap alternatives per K4 metric:",dict(sorted(Counter(len(a) for _,a in data).items())),
      "distinct orbit relations",len(rels),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=array<U,20>;
struct Metric{array<int,6> q; int robust;vector<int> alt;};
int key(int a,int b,int c,int d){
 array<int,7> t{};
 for(int j=0;j<7;j++) t[j]=((a>>j)&1)+2*((b>>j)&1)+4*((c>>j)&1)+8*((d>>j)&1);
 sort(t.begin(),t.end());int k=0;for(int x:t)k=(k<<4)|x;return k;
}
bool ok(int a,int b,int c){int s=a+b+c;return 2*max({a,b,c})<=s&&s<=9;}
int main(){
 int nr,nq,nl;cin>>nr>>nq>>nl;
 vector<int>T;for(int a=0;a<128;a++)if(__builtin_popcount((unsigned)a)==3)T.push_back(a);
 vector<array<int,4>> R(nr);map<int,int>id;
 vector<pair<int,int>> pairs;map<pair<int,int>,int> reg;
 auto ix=[&](int a,int b){
   auto p=make_pair(a,b);if(!reg.count(p)){int k=pairs.size();reg[p]=k;pairs.push_back(p);}return reg[p];
 };
 vector<int>A(nr),B(nr);
 for(int i=0;i<nr;i++){auto&r=R[i];for(int&v:r)cin>>v;id[key(r[0],r[1],r[2],r[3])]=i;
 A[i]=ix(r[0],r[1]);B[i]=ix(r[2],r[3]);}
 vector<string> live(nl);vector<vector<int>>rep(nl);
 for(int i=0;i<nl;i++){cin>>live[i];for(int r=0;r<nr;r++)if(live[i][r]=='1')rep[i].push_back(r);}
 vector<Metric>M(nq);vector<int>gr[5][5];
 for(int i=0;i<nq;i++){auto&m=M[i];for(int&x:m.q)cin>>x;int l;cin>>m.robust>>l;m.alt.resize(l);
 for(int&x:m.alt)cin>>x;gr[m.q[0]][m.q[5]].push_back(i);}
 int np=pairs.size();vector<vector<unsigned short>> orbit(np);
 for(int i=0;i<np;i++)for(int c:T)for(int d:T)orbit[i].push_back(id.at(key(pairs[i].first,pairs[i].second,c,d)));
 auto mk=[&](int rel,int i){Bits b{};auto&s=live[rel];auto&o=orbit[i];for(int t=0;t<1225;t++)
 if(s[o[t]]=='1')b[t>>6]|=U(1)<<(t&63);return b;};
 vector<vector<Bits>> masks(nl);for(auto&m:M)if(masks[m.robust].empty()){
 masks[m.robust].resize(np);for(int i=0;i<np;i++)masks[m.robust][i]=mk(m.robust,i);}
 unordered_map<unsigned long long,Bits> extra;
 auto get=[&](int rel,int i)->const Bits&{if(!masks[rel].empty())return masks[rel][i];
 auto k=(unsigned long long)rel*np+i;auto it=extra.find(k);if(it!=extra.end())return it->second;
 return extra.emplace(k,mk(rel,i)).first->second;};
 auto join=[&](array<int,3> s){
 for(int r:rep[s[0]]){const auto&u=get(s[1],A[r]);const auto&v=get(s[2],B[r]);
 for(int k=0;k<20;k++)if(u[k]&v[k])return true;}return false;};
 long long hist[5]={}, joins[4]={};int show=0;
 const int cr[2][2]={{1,2},{3,4}};
 for(int ra=1;ra<=4;ra++)for(int rb=ra;rb<=4;rb++)for(int rc=rb;rc<=4;rc++)
 for(int x:gr[ra][rb])for(int y:gr[ra][rc])for(int z:gr[rb][rc]){
 auto&a=M[x].q,&b=M[y].q,&c=M[z].q;bool valid=true;
 for(int i=0;i<2&&valid;i++)for(int j=0;j<2&&valid;j++)for(int k=0;k<2;k++)
 if(!ok(a[cr[i][j]],b[cr[i][k]],c[cr[j][k]])){valid=false;break;}if(!valid)continue;
 array<int,3> g{x,y,z},s{M[x].robust,M[y].robust,M[z].robust};
 joins[0]++;
 if(join(s)){hist[0]++;continue;}
 // Split the universal quantifier over actual spokes only where required.
 array<int,3> order{0,1,2};sort(order.begin(),order.end(),[&](int i,int j){return M[g[i]].alt.size()<M[g[j]].alt.size();});
 int deep=0;
 auto dfs=[&](auto&self,int n)->bool{
 if(n==3)return false;int j=order[n],saved=s[j];
 for(int e:M[g[j]].alt){s[j]=e;joins[n+1]++;deep=max(deep,n+1);
 if(!join(s)&&!self(self,n+1))return false;}s[j]=saved;return true;};
 if(dfs(dfs,0))hist[deep]++;else{hist[4]++;if(show++<5){
 cout<<"unresolved local-product profile metric IDs "<<x<<" "<<y<<" "<<z<<" relations ";
 for(int e:s)cout<<e<<" ";cout<<endl;}}
 }
 cout<<"metrics certified by max split depth 0,1,2,3 then unresolved:";
 for(auto v:hist)cout<<" "<<v;cout<<"\nexact join counts:";for(auto v:joins)cout<<" "<<v;cout<<endl;
}
'''
lines=[f"{len(R)} {len(Q)} {len(rels)}"]+[" ".join(map(str,r)) for r in R]
lines += [format(x,f"0{len(R)}b")[::-1] for x in rels]
lines += [" ".join(map(str,(*q,b,len(a),*a))) for q,(b,a) in zip(Q,data)]
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"; f.write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(lines),text=True,check=True,timeout=195)

G=nx.Graph()
for i in range(3):
    j=(i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
gs=[G]; buckets=defaultdict(list)
def sig(g):return tuple(sorted(d for _,d in g.degree()))
buckets[sig(G)].append(G)
for g in gs:
    em=nx.check_planarity(g)[1]
    for u,v in g.edges():
        a,b=em[u][v]["cw"],em[u][v]["ccw"]
        if a==b or g.has_edge(a,b):continue
        f=g.copy();f.remove_edge(u,v);f.add_edge(a,b)
        pool=buckets[sig(f)]
        if not any(nx.is_isomorphic(f,z) for z in pool):
            pool.append(f);gs.append(f)
def caps(g):
    return min((tuple(sorted((g.degree(v) for v in s),reverse=True)),s)
               for s in combinations(sorted(g),3) if not g.subgraph(s).number_of_edges())
print("minimum cap degrees (lexicographically minimizing descending triple):",
      dict(sorted(Counter(caps(g)[0] for g in gs).items())))
```


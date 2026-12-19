```python
from pathlib import Path
import itertools as I, subprocess, networkx as nx

def core():
    g=nx.Graph([(0,1)])
    for w,(u,v) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        g.add_edges_from([(u,w),(w,v)])
    return g
h=core()
nx.add_cycle(h,range(9,14))
j=nx.Graph()
for c in [(0,1,2),(5,8,9),(3,6,4,7)]: nx.add_cycle(j,c)
raw=[]
for tag,g,joins in [('H',h,[(i,i+5) for i in range(4,9)]),('J',j,[(0,3),(1,4),(2,5),(6,8),(7,9)])]:
    g.add_edges_from(joins)
    for inds in I.combinations(range(5),3):
        s=g.copy()
        s.remove_edges_from(joins[i] for i in inds)
        if nx.is_connected(s): raw.append((tag+''.join(map(str,inds)),s))
for name,g,t in [('P',nx.cycle_graph(5),0),('K02',core(),4),('K23',core(),8)]:
    n=len(g); nx.add_cycle(g,[n,n+1,n+2]); g.add_edge(t,n); raw.append((name,g))
sh=[]
for name,g in raw:
    k=next((k for k,(_,s) in enumerate(sh) if nx.is_isomorphic(s,g)),None)
    if k is None: sh.append((name,g))
    else: print(name,'isomorphic to',sh[k][0])
with open('shores.dat','w') as f:
    print(len(sh),file=f)
    for name,g in sh:
        ports=sorted(v for v,d in g.degree if d==2)
        print(name,len(g),g.number_of_edges(),*ports,file=f)
        for u,v in sorted(g.edges()): print(u,v,file=f)

Path('engine.hpp').write_text(r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using Bits=vector<U>;
const int NN=2985984;
int lp[12],rp[12],en[4][4],revp[12],ids[NN];
using Row=array<unsigned char,6>;
vector<Row> reps; vector<int> revID;
int power12[]={248832,20736,1728,144,12,1};
inline int code(const Row &r){int z=0;for(int a:r)z=12*z+a;return z;}
void init(){
 int n=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b){lp[n]=a;rp[n]=b;en[a][b]=n++;}
 for(int j=0;j<12;j++)revp[j]=en[rp[j]][lp[j]];
 memset(ids,-1,sizeof(ids));
 vector<array<int,12>> pm;array<int,4> p={0,1,2,3};
 do{array<int,12> m;for(int k=0;k<12;k++)m[k]=en[p[lp[k]]][p[rp[k]]];pm.push_back(m);}while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<NN;i++)if(ids[i]<0){
   Row r;int q=i;for(int k=5;k>=0;k--){r[k]=q%12;q/=12;}
   int id=reps.size();reps.push_back(r);for(auto&m:pm){int z=0;for(int k:r)z=z*12+m[k];ids[z]=id;}
 }
 for(auto r:reps){for(auto& x:r)x=revp[x];revID.push_back(ids[code(r)]);}
}
int blocks(){return (reps.size()+63)/64;}
void put(Bits& b,int i){b[i>>6]|=1ULL<<(i&63);}
bool get(const Bits& b,int i){return (b[i>>6]>>(i&63))&1;}
int card(const Bits& b){int n=0;for(U x:b)n+=__builtin_popcountll(x);return n;}
struct Shore{
 string name;int n; array<int,6> ports; vector<vector<int>> adj; vector<int> col,order;
 Bits table;
 void dfs(int d,int mx){
   if(d==n){Row r;extend(0,r);return;}
   int v=order[d];
   for(int a=0;a<min(4,mx+2);a++){
     bool ok=true;col[v]=a;
     for(int u:adj[v]){
       if(col[u]==a){ok=false;break;}
       if(adj[u].size()==3){int mask=0;bool all=true;for(int w:adj[u])if(col[w]<0)all=false;else mask|=1<<col[w];
         if(all && __builtin_popcount(mask)!=2){ok=false;break;}}
     }
     if(ok)dfs(d+1,max(mx,a));col[v]=-1;
   }
 }
 void extend(int i,Row&r){
   if(i==6){put(table,ids[code(r)]);return;}
   int v=ports[i], a=col[adj[v][0]],b=col[adj[v][1]];
   for(int c=0;c<4;c++)if(c!=col[v] && __builtin_popcount((1<<a)|(1<<b)|(1<<c))==2){
     r[i]=en[col[v]][c];extend(i+1,r);}
 }
 void read(istream& f){int m;f>>name>>n>>m;for(int&v:ports)f>>v;adj.resize(n);
   while(m--){int u,v;f>>u>>v;adj[u].push_back(v);adj[v].push_back(u);}
 }
 void calc(){col.assign(n,-1);order.clear();while((int)order.size()<n){int best=-1,sc=-1;
   for(int v=0;v<n;v++)if(col[v]<0){int t=adj[v].size();for(int u:adj[v])if(col[u]>=0)t+=10;if(t>sc){sc=t;best=v;}}
   col[best]=0;order.push_back(best);}
   fill(col.begin(),col.end(),-1);table.assign(blocks(),0);dfs(0,-1);
 }
};
vector<Shore> shores(){ifstream f("shores.dat");int n;f>>n;vector<Shore>s(n);for(auto&x:s)x.read(f);return s;}
void load(vector<Shore>&s){ifstream f("base.bin",ios::binary);assert(f);for(auto&x:s){x.table.resize(blocks());f.read((char*)x.table.data(),blocks()*8);assert(f);}}
''')
Path('base.cpp').write_text(r'''
#include "engine.hpp"
int main(){init();auto s=shores();ofstream f("base.bin",ios::binary);
 cout<<"six-pair palette orbits "<<reps.size()<<endl;
 for(auto&x:s){x.calc();f.write((char*)x.table.data(),blocks()*8);
 cout<<x.name<<" rows "<<card(x.table)<<"; idle fibres (min:max across 30 ordered idle choices, labelled active rows):";
 array<int,7> mi,ma;mi.fill(99999);ma.fill(0);
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
   array<int,7> ct={};int idle[7]={en[0][1],en[0][2],en[1][0],en[1][2],en[2][0],en[2][1],en[2][3]};
   for(int h=0;h<7;h++){Row r;r[i]=0;r[j]=idle[h];for(int z=0;z<20736;z++){int q=z;for(int k=5;k>=0;k--)if(k!=i&&k!=j){r[k]=q%12;q/=12;}ct[h]+=get(x.table,ids[code(r)]);}
   mi[h]=min(mi[h],ct[h]);ma[h]=max(ma[h],ct[h]);}
 }for(int h=0;h<7;h++)cout<<" "<<mi[h]<<":"<<ma[h];cout<<endl;}
}
''')
subprocess.run(['g++','-std=c++17','-O3','-march=native','base.cpp','-o','base'],check=True)
subprocess.run(['./base'],check=True)
```

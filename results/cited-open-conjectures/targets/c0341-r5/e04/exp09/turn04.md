```python
import itertools as it, tempfile, subprocess, shutil, time
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# The previous representative count was below 303621/4. Re-enumerate:
# a forbidden pattern of size one must be removed from the initial domain.
start=time.monotonic()
d=Path(tempfile.mkdtemp(prefix="repair4-",dir=".")).resolve()
print("workspace",d,flush=True)
B=nx.icosahedral_graph()
def edge(a,b): return min(a,b),max(a,b)
be=sorted(edge(a,b) for a,b in B.edges())
mid={e:i+12 for i,e in enumerate(be)}
M=nx.Graph()
for (a,b),m in mid.items(): M.add_edges_from(((a,m),(b,m)))
for a,b,c in it.combinations(range(12),3):
    if (a,b) in mid and (a,c) in mid and (b,c) in mid:
        x,y,z=mid[a,b],mid[a,c],mid[b,c]
        M.add_edges_from(((x,y),(y,z),(z,x)))
me=sorted(edge(a,b) for a,b in M.edges())
def lift(t): return tuple(t)+tuple(mid[edge(t[a],t[b])] for a,b in be)
def im(f,e): return edge(f[e[0]],f[e[1]])
r=lift((1,5,4,10,7,0,11,2,6,3,9,8))
oo=sorted({tuple(sorted((e,im(r,e),im(r,im(r,e))))) for e in me})
oid={e:i for i,o in enumerate(oo) for e in o}
adj=[[(v,1<<oid[edge(u,v)]) for v in M[u]] for u in range(42)]
bad=set()
def dfs(a,v,seen,l,m):
    for b,f in adj[v]:
        if b==a:
            if l in (2,4,6): bad.add(m|f)
        elif l<6 and b>a and not seen>>b&1: dfs(a,b,seen|1<<b,l+1,m|f)
for v in range(42): dfs(v,v,1<<v,0,0)
pats=[]
for m in sorted(bad,key=lambda x:(x.bit_count(),x)):
    if not any((p&m)==p for p in pats): pats.append(m)
sym=set()
for f in nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter():
    h=lift(tuple(f[i] for i in range(12)))
    ims=[{oid[im(h,e)] for e in o} for o in oo]
    if all(len(x)==1 for x in ims): sym.add(tuple(next(iter(x)) for x in ims))
emb=nx.check_planarity(M)[1]
print("minimal forbidden patterns by size",sorted(Counter(map(int.bit_count,pats)).items()),
      "induced symmetries",len(sym),flush=True)
assert len(pats)==514 and len(sym)==4
(d/"data").write_text("\n".join([" ".join(map(str,pats))]+[" ".join(map(str,s)) for s in sorted(sym)]+
                     [" ".join(str(x) for e in o for x in e) for o in oo]+
                     [" ".join(map(str,[len(M[v]),*emb.neighbors_cw_order(v)])) for v in range(42)])+"\n")
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <cassert>
using namespace std; using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);} int lo(U x){return __builtin_ctzll(x);}
const U ALL=(1ULL<<40)-1;
vector<U> inc[40],pats; U trans[4][4][1024],ban;
int ep[40][3][2]; vector<int> ringv[42];
long long sols,reps,checkcount; int hist[21]{};
ofstream rows,cores; map<string,int> ids;
int coreid(U live,const U *g){
    // Canonical BFS code of the inherited plane embedding. Equality of
    // codes implies graph isomorphism even for different original labels.
    int mindeg=43; for(U q=live;q;q&=q-1)mindeg=min(mindeg,pc(g[lo(q)]));
    string best;
    for(U q=live;q;q&=q-1){
        int root=lo(q); if(pc(g[root])!=mindeg)continue;
        for(U z=g[root];z;z&=z-1)for(int dir:{-1,1}){
            int lab[42],qv[42],ref[42],n=1;fill(lab,lab+42,-1);
            lab[root]=0;qv[0]=root;ref[root]=lo(z); string code;
            for(int i=0;i<n;i++){
                int v=qv[i];auto &r=ringv[v];int m=r.size();
                int j=find(r.begin(),r.end(),ref[v])-r.begin();
                assert(j<m);code+=char(64+pc(g[v]));
                for(int h=0;h<m;h++,j=(j+dir+m)%m){
                    int w=r[j];if(!(g[v]>>w&1))continue;
                    if(lab[w]<0){lab[w]=n;qv[n++]=w;ref[w]=v;}
                    code+=char(33+lab[w]);
                }
            }
            if(best.empty()||code<best)best=code;
        }
    }
    auto p=ids.emplace(best,ids.size()+1);
    if(p.second){
        int lab[42],n=0;for(U q=live;q;q&=q-1)lab[lo(q)]=n++;
        cores<<p.first->second<<" "<<n;
        for(U q=live;q;q&=q-1){
            int v=lo(q);for(U z=g[v]&q;z;z&=z-1)cores<<" "<<lab[v]*64+lab[lo(z)];
        }cores<<"\n";
    }return p.first->second;
}
void inspect(U s){
    ++sols; int stab=0;
    for(int k=0;k<4;k++){U z=0;
        for(int j=0;j<4;j++)z|=trans[k][j][(s>>(10*j))&1023];
        if(z<s)return;
        stab+=(z==s);
    }
    assert(stab && 4%stab==0);checkcount+=4/stab;++reps;
    for(U f:pats)assert((f&s)!=f);
    U g[42]={},reach[42][8];
    for(U q=s;q;q&=q-1)for(auto &e:ep[lo(q)]){
        g[e[0]]|=1ULL<<e[1];g[e[1]]|=1ULL<<e[0];
    }
    for(int v=0;v<42;v++){
        reach[v][0]=1ULL<<v;
        for(int l=1;l<8;l++){U z=0;for(U q=reach[v][l-1];q;q&=q-1)z|=g[lo(q)];
            reach[v][l]=z;}
        assert(!(reach[v][7]>>v&1));
    }
    int eff=0;
    for(U q=ALL^s;q;q&=q-1){
        auto &e=ep[lo(q)][0]; U b=1ULL<<e[1]; bool non=false;
        for(int l=2;l<=5;l++)if(!((reach[e[0]][7-l]|reach[e[0]][l])&b))non=true;
        eff+=non;
    }
    hist[eff]++; if(!eff)return;
    U live=(1ULL<<42)-1;
    // Delete u if its open neighborhood is included in v's. The map
    // u -> v is a homomorphism, so a coloring of the core lifts exactly.
    bool change=true;
    while(change && pc(live)>1){
        change=false;
        for(U q=live;q&&!change;q&=q-1){
            int u=lo(q);
            for(U z=live^(1ULL<<u);z;z&=z-1)if(!(g[u]&~g[lo(z)])){
                for(U h=g[u];h;h&=h-1)g[lo(h)]&=~(1ULL<<u);
                live^=1ULL<<u;change=true;break;
            }
        }
    }
    rows<<hex<<s<<dec<<" "<<eff;
    while(live){
        U comp=0,layer=live&-live;
        while(layer){comp|=layer; U more=0;for(U q=layer;q;q&=q-1)more|=g[lo(q)];
            layer=more&~comp;}
        live^=comp;if(pc(comp)>2)rows<<" "<<coreid(comp,g);
    }rows<<"\n";
}
void solve(U pos,U av,int need){
    if(!need){
        if(av)return;
        for(U q=ALL&~(pos|ban);q;q&=q-1){
            bool blocked=false;for(U f:inc[lo(q)])if(!(f&~pos)){blocked=true;break;}
            if(!blocked)return;
        }
        inspect(pos);return;
    }
    while(pc(av)>=need){
        U b=av&-av;av^=b;U next=av;
        for(U f:inc[lo(b)]){U z=f&~pos;if(!(z&(z-1)))next&=~z;}
        solve(pos|b,next,need-1);
    }
}
int main(int argc,char**argv){
    string d=argv[1];ifstream in(d+"/data");rows.open(d+"/rows");cores.open(d+"/cores");
    for(int k=0;k<514;k++){U f;in>>f;pats.push_back(f);
        if(pc(f)==1)ban|=f;
        for(U q=f;q;q&=q-1)inc[lo(q)].push_back(f^(q&-q));
    }
    for(int k=0;k<4;k++){int p[40];for(int &v:p)in>>v;
        for(int j=0;j<4;j++)for(int i=1;i<1024;i++)
            trans[k][j][i]=trans[k][j][i&(i-1)]|(1ULL<<p[10*j+lo(i)]);
    }
    for(auto &o:ep)for(auto &e:o)in>>e[0]>>e[1];
    for(auto &r:ringv){int n;in>>n;r.resize(n);for(int &v:r)in>>v;}assert(in);
    solve(0,ALL^ban,20);
    cout<<"valid maximal masks "<<sols<<" canonical "<<reps<<" orbit-size sum "<<checkcount<<"\n";
    assert(sols==checkcount);
    for(int i=0;i<=20;i++)if(hist[i])cout<<i<<":"<<hist[i]<<" ";
    cout<<"\nunique effective-seed component codes "<<ids.size()<<endl;
}
'''
(d/"new.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native",str(d/"new.cpp"),"-o",str(d/"enum")],check=True)
subprocess.run([str(d/"enum"),str(d)],check=True,timeout=185)
print("enumeration elapsed",round(time.monotonic()-start,1),flush=True)
rows=[line.split() for line in (d/"rows").read_text().splitlines()]
freq=Counter(int(i) for _,_,*ids in rows for i in ids)
core={}
for line in (d/"cores").read_text().splitlines():
    i,n,*edges=map(int,line.split());G=nx.Graph();G.add_nodes_from(range(n))
    G.add_edges_from(divmod(e,64) for e in edges);core[i]=G
print("core size histogram",sorted(Counter(map(len,core.values())).items()),flush=True)
# Only effective seeds with chi_f >= 66/29 can still be the logged
# seed. Use primal witnesses with a strictly smaller ratio to exclude
# seeds; infeasibility or equality is NOT inferred from numerical output.
ok=set(); pending={}
for i in sorted(core,key=lambda j:(-freq[j],len(core[j]),j)):
    if time.monotonic()-start>258: break
    G=core[i]
    if nx.is_bipartite(G): ok.add(i);continue
    J=list(nx.find_cliques(nx.complement(G)))
    v=[x for I in J for x in I]
    p=np.cumsum([0]+list(map(len,J)))
    C=csc_matrix((np.ones(len(v),dtype=np.int32),v,p),shape=(len(G),len(J)))
    z=linprog(np.ones(len(J)),A_ub=-C,b_ub=-np.ones(len(G)),method="highs")
    assert z.success
    q=np.ceil(np.maximum(z.x,0)*1000000).astype(np.int64)
    A=int((C@q).min());W=int(q.sum())
    if 29*W<66*A: ok.add(i)
    else: pending[i]=(round(z.fun,10),freq[i])
(d/"ok").write_text(" ".join(map(str,sorted(ok))))
remaining=[(m,e,ids) for m,e,*ids in rows if any(int(i) not in ok for i in ids)]
print("exact primal exclusions on cores",len(ok),"LP pending",len(pending),
      "pending ratio histogram",Counter(z[0] for z in pending.values()).most_common(10),
      "effective seeds not excluded",len(remaining),"examples",remaining[:6],
      "elapsed",round(time.monotonic()-start,1),flush=True)
```

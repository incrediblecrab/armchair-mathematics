```python
from pathlib import Path
import subprocess, time, collections, itertools
import networkx as nx
w=Path("/tmp/packing_lobes_r8hfg_ou")
(w/"states.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <cstdint>
using namespace std;
int n,p,distv[12][12],rad[4]={1,1,2,3},maskv[4],banv[12][4],col[12],ports[3],lookup[3][4][4096];
set<int> joint;
long long ways;
void visit(int i){
    if(i==n){
        int key=0;
        for(int j=p-1;j>=0;j--){
            int q=0;
            for(int c=0;c<4;c++)q=q*(rad[c]+2)+lookup[j][c][maskv[c]];
            key=key*180+q;
        }
        joint.insert(key);++ways;return;
    }
    for(int c=0;c<(i?4:4);c++)if(!(maskv[c]&banv[i][c])){
        maskv[c]^=1<<i;visit(i+1);maskv[c]^=1<<i;
    }
}
int main(int argc,char **argv){
    ifstream in(argv[1]);ofstream out(argv[2]);
    while(in>>n>>p){
        int row[12],deg[12]{};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)distv[i][j]=(i==j?0:30);
        for(int i=0;i<n;i++){
            in>>row[i];for(int j=0;j<i;j++)if(row[i]>>j&1){
                distv[i][j]=distv[j][i]=1;++deg[i];++deg[j];
            }
        }
        for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            distv[i][j]=min(distv[i][j],distv[i][k]+distv[k][j]);
        for(int i=0,h=0;i<n;i++){
            if(deg[i]==2)ports[h++]=i;
            for(int c=0;c<4;c++){
                banv[i][c]=0;
                for(int j=0;j<i;j++)if(distv[i][j]<=rad[c])banv[i][c]|=1<<j;
            }
        }
        for(int j=0;j<p;j++)for(int c=0;c<4;c++){
            lookup[j][c][0]=rad[c]+1;
            for(int m=1;m<(1<<n);m++)lookup[j][c][m]=min(lookup[j][c][m&(m-1)],distv[ports[j]][__builtin_ctz(m)]);
        }
        ways=0;joint.clear();visit(0);
        out<<ways<<" "<<joint.size();
        for(int s:joint)out<<" "<<s;
        out<<"\n";
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3",str(w/"states.cpp"),"-o",str(w/"states")],check=True)
t=time.monotonic()
subprocess.run([str(w/"states"),str(w/"blocks"),str(w/"tables")],check=True,timeout=200)
print("seconds",round(time.monotonic()-t,2))
rad=(1,1,2,3)
V=list(itertools.product(*(range(r+2) for r in rad)))
def tri(S):
    for hub in itertools.combinations(range(4),3):
        forced=0
        for i in range(3):
            ok=[q for q in S if all(V[q][c]+1+(j!=i)>rad[c] for j,c in enumerate(hub))]
            if not ok: break
            forced+=all(V[q][3]==0 for q in ok)
        else:
            if forced<=1:return hub
    return None
seeds=set(); stat={}; near=collections.Counter(); ctx=set()
atlas=collections.Counter()
for g in nx.graph_atlas_g():
    if g and nx.is_connected(g):
        ds=list(dict(g.degree()).values())
        if set(ds)<={2,3} and 1<=ds.count(2)<=3:atlas[len(g),ds.count(2)]+=1
for line,tline in zip((w/"blocks").open(),(w/"tables").open(),strict=True):
    n,p,*rows=map(int,line.split()); ways,num,*keys=map(int,tline.split())
    assert len(keys)==num and ways>0
    z=stat.setdefault((n,p),[0,0,0,0]);z[0]+=1;z[1]+=ways;z[2]+=num;z[3]=max(z[3],num)
    if p==1:
        s=frozenset(keys);seeds.add(s)
        g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from((i,j) for i in range(n) for j in range(i) if rows[i]>>j&1)
        r=next(i for i in g if g.degree(i)==2)
        near[n,g.has_edge(*g[r]),max(V[q][2] for q in s)<=1,max(V[q][3] for q in s)<=2]+=1
    for k in keys:
        for i in range(p):ctx.add(k%180);k//=180
assert {k:v[0] for k,v in stat.items() if k[0]<=7}==dict(atlas)
def effect(S):
    return tuple(frozenset((V[q][2]==0,min(2,V[q][3])) for q in S if all(a+b+1>r for a,b,r in zip(V[k],V[q],rad))) for k in sorted(ctx))
print("order,ports: blocks,colourings,total joint rows,largest table",stat)
print("all contexts",len(ctx),"seed sets",len(seeds),"distinct child behaviours",len({effect(s) for s in seeds}))
print("seed tests (n,parallel,A forced,B forced):",dict(near))
print("seed triangle failures",sum(tri(s) is None for s in seeds),"sizes",sorted(collections.Counter(map(len,seeds)).items()))
```

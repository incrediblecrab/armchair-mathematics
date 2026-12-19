```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import networkx as nx
import subprocess, shutil

# Target the unresolved eight-odd-face branch at a=16 via folding.
# Test the possible 9-angulation images whose plane dual consists of
# parallel bundles on a simple plane triangulation (zero bundles allowed).
# This round does NOT assume that these templates exhaust all folded images.
# A (7:3)-coloring of an image pulls back regardless of fold-fiber sizes.
def triangulations(n):
    g=nx.complete_graph(4)
    for u in range(4,n):
        t=next(t for t in combinations(g,3) if all(g.has_edge(x,y) for x,y in combinations(t,2))
               and sum(1 for _ in ())==0 and set(t)=={0,1,u-2})
        g.add_edges_from((x,u) for x in t)
    out=[g]
    for g in out:
        ok,emb=nx.check_planarity(g)
        assert ok
        for u,w in g.edges():
            x=emb.traverse_face(u,w)[2]
            y=emb.traverse_face(w,u)[2]
            if x==y or g.has_edge(x,y): continue
            h=g.copy()
            h.remove_edge(u,w)
            h.add_edge(x,y)
            if not any(nx.is_isomorphic(h,q) for q in out): out.append(h)
    return out

data=[]
for n in (4,6,8):
    gs=triangulations(n)
    assert len(gs)=={4:1,6:2,8:14}[n]
    for g in gs:
        emb=nx.check_planarity(g)[1]
        face={}
        nf=0
        for x in g:
            for y in g[x]:
                if (x,y) not in face:
                    z=emb.traverse_face(x,y)
                    assert len(z)==3
                    for a,b in zip(z,z[1:]+z[:1]): face[a,b]=nf
                    nf+=1
        # Order rows by smallest residual support degree.
        tmp=g.copy()
        order=[]
        while tmp:
            u=min(tmp,key=lambda x:(tmp.degree(x),x))
            order.append(u)
            tmp.remove_node(u)
        edges=sorted((min(order.index(x),order.index(y)),max(order.index(x),order.index(y)),
                      face[x,y],face[y,x]) for x,y in g.edges())
        data.append(" ".join(map(str,[n,len(edges),nf]+[z for e in edges for z in e])))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
const U ALL=(U(1)<<35)-1;
int n,m,p,eu[18],ev[18],f1[18],f2[18],ell[18],remd[8],last[8],w[8][8],color[12];
U compat[10][35],distmask[35][35]; int triples[35];
long long generated,eligible,calls,steps;
bool cutoff,failed;
Clock::time_point deadline;

bool colorable(array<U,12> dom){
    // Arc consistency on the exact endpoint relations of private paths:
    // even length 2j permits intersection >=3-j, odd 2j+1 permits <=j.
    bool change=true;
    while(change){
      change=false;
      for(int e=0;e<m;e++){
        int l=ell[e];if(l>=6)continue;
        int i=f1[e],j=f2[e];
        for(int pass=0;pass<2;pass++,swap(i,j)){
          U a=dom[i],b=dom[j];
          if(b==ALL)continue;
          U ok=0;
          if(__builtin_popcountll(b)<__builtin_popcountll(a)){
            for(U t=b;t;t&=t-1){ok|=compat[l][__builtin_ctzll(t)];if((ok&a)==a)break;}
            ok&=a;
          }else{
            for(U t=a;t;t&=t-1)if(compat[l][__builtin_ctzll(t)]&b)ok|=t&-t;
          }
          if(!ok)return false;
          if(ok!=a){dom[i]=ok;change=true;}
        }
      }
    }
    int j=-1,best=36;
    for(int i=0;i<p;i++){int b=__builtin_popcountll(dom[i]);if(b>1&&b<best){best=b;j=i;}}
    if(j<0){
      for(int i=0;i<p;i++)color[i]=__builtin_ctzll(dom[i]);
      for(int e=0;e<m;e++)assert(compat[ell[e]][color[f1[e]]]>>color[f2[e]]&1);
      return true;
    }
    for(U t=dom[j];t;t&=t-1){auto d=dom;d[j]=t&-t;if(colorable(d))return true;}
    return false;
}
void check(){
    for(int i=0;i<n;i++)if(remd[i])return;
    generated++;
    // A separating dual odd cut is exactly an odd Eulerian primal edge
    // set. With all singleton cuts 9, only triples can additionally fail
    // for n=4,6,8 (use complements). Also require connected support.
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        if(w[i][j]+w[j][k]+w[i][k]>9)return;
    int seen=1;for(int z=0;z<n;z++)for(int i=0;i<n;i++)if(seen>>i&1)
        for(int j=0;j<n;j++)if(w[i][j])seen|=1<<j;
    if(seen!=(1<<n)-1)return;
    eligible++;
    // First reuse a concrete previous coloring, checking every edge.
    bool ok=true;for(int e=0;e<m;e++)if(!(compat[ell[e]][color[f1[e]]]>>color[f2[e]]&1)){
        ok=false;break;
    }
    if(ok)return;
    array<U,12>d;d.fill(ALL);d[0]=1;calls++;
    if(!colorable(d)){
       printf("uncolorable folded template (NOT a fractional witness):");
       for(int e=0;e<m;e++)printf(" (%d,%d;%d)",eu[e],ev[e],ell[e]);
       puts("");fflush(stdout);failed=true;
    }
}
void gen(int e){
 if(failed||cutoff)return;
 if((++steps&32767)==0&&Clock::now()>deadline){cutoff=true;return;}
 if(e==m){check();return;}
 int i=eu[e],j=ev[e],hi=min(remd[i],remd[j]),lo=0;
 if(last[i]==e)lo=remd[i];
 if(last[j]==e)lo=max(lo,remd[j]);
 for(int z=lo;z<=hi;z++){
    remd[i]-=z;remd[j]-=z;w[i][j]=w[j][i]=ell[e]=z;
    gen(e+1);
    remd[i]+=z;remd[j]+=z;
    if(cutoff||failed)break;
 }
 w[i][j]=w[j][i]=0;
}
int main(){
 int k=0;for(int t=0;t<128;t++)if(__builtin_popcount(t)==3)triples[k++]=t;
 for(int l=0;l<=9;l++)for(int i=0;i<35;i++)for(int j=0;j<35;j++){
    int h=__builtin_popcount(triples[i]&triples[j]);
    if(l%2?h<=l/2:3-h<=l/2)compat[l][i]|=U(1)<<j;
 }
 int id=0;
 while(scanf("%d%d%d",&n,&m,&p)==3){
    for(int e=0;e<m;e++){
       assert(scanf("%d%d%d%d",&eu[e],&ev[e],&f1[e],&f2[e])==4);
       last[eu[e]]=last[ev[e]]=e;
    }
    fill(remd,remd+n,9);generated=eligible=calls=steps=0;failed=cutoff=false;
    deadline=Clock::now()+chrono::seconds(n==8?14:20);
    gen(0);
    printf("template %d odd faces %d %s; degree-9 assignments %lld; eligible %lld; fresh coloring solves %lld\n",
           id++,n,failed?"FAILED":cutoff?"PARTIAL":"EXHAUSTED",generated,eligible,calls);
    fflush(stdout);
 }
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"ang.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-std=c++17","-O3",
                    str(p/"ang.cpp"),"-o",str(p/"ang")],check=True)
    subprocess.run([str(p/"ang")],input="\n".join(data),text=True,check=True,timeout=269)
```

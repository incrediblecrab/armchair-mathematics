```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import sys

import networkx as nx
import numpy as np

kernels = [
    [(0,1),(0,5),(0,19),(1,2),(1,18),(2,3),(2,15),(3,4),(3,6),(4,5),
     (4,11),(5,14),(6,7),(6,11),(7,8),(7,15),(8,9),(8,17),(9,10),(9,12),
     (10,11),(10,14),(12,13),(12,17),(13,14),(13,19),(15,16),(16,17),
     (16,18),(18,19)],
    [(0,1),(0,4),(0,13),(1,2),(1,11),(2,3),(2,19),(3,4),(3,17),(4,15),
     (5,6),(5,9),(5,16),(6,7),(6,18),(7,8),(7,10),(8,9),(8,12),(9,14),
     (10,11),(10,19),(11,12),(12,13),(13,14),(14,15),(15,16),(16,17),
     (17,18),(18,19)]
]
# Both kernels are themselves triangle-free. Temporarily shorten every
# length-3 path to a direct edge. Thus we need only distinguish disjoint
# triples (direct) from intersecting triples (length 2, equality allowed).
# This relaxation of the common-witness test still certifies every actual
# assignment, since disjoint endpoint triples extend along a length-3 path.
for E in kernels:
    G = nx.Graph(E)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert len(G)==20 and len(E)==30 and set(dict(G.degree()).values())=={3}

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t;using Q=uint64_t;using Bits=vector<Q>;
static int pc(Q x){return __builtin_popcountll(x);}
static int ix(Q x){return __builtin_ctzll(x);}
static bool subset(const Bits&a,const Bits&b){
  for(unsigned j=0;j<a.size();j++)if(a[j]&~b[j])return false;
  return true;
}
struct St{Bits a;int count;U direct;};
extern "C" int check(const int *edges,const int *pal,int strong,int*out,double seconds){
  const int n=20,m=30;U adj[n]={},ei[n][n]={};
  for(int j=0;j<m;j++){
    int u=edges[2*j],v=edges[2*j+1];adj[u]|=1u<<v;adj[v]|=1u<<u;
    ei[u][v]=ei[v][u]=1u<<j;
  }
  auto until=chrono::steady_clock::now()+chrono::milliseconds((int)(seconds*1000));
  const U all=(1u<<n)-1;
  vector<U> nb(all+1),fr(all+1);vector<Q>cost(all+1);vector<int>last(all+1);
  for(U s=1;s<=all;s++)nb[s]=nb[s&(s-1)]|adj[ix(s)];
  for(U s=1;s<=all;s++){
    fr[s]=s&nb[all^s];Q best=~(Q)0;
    for(U q=s;q;q&=q-1){
      int v=ix(q);U p=s^(1u<<v);
      int width=pc(fr[p]);
      // Saturate irrelevant large widths; the optimum has width <=6.
      Q c=cost[p]+(Q(1)<<(4*min(width,12)))*(1+pc(s&adj[v]));
      if(c<best){best=c;last[s]=v;}
    }
    cost[s]=best;
  }
  vector<int>ord;
  for(U s=all;s;s^=1u<<last[s])ord.push_back(last[s]);
  reverse(ord.begin(),ord.end());
  U done=0;vector<int>front;vector<St> now={St{Bits(1,1),1,0}};
  for(int v:ord){
    U next=done|(1u<<v),edge[3],valid=0;int b=front.size(),k=0;
    vector<int> nf,indices,neigh;
    for(int h=0;h<b;h++){
      int u=front[h];
      if(fr[next]>>u&1){nf.push_back(u);indices.push_back(h);}
      if(adj[v]>>u&1){neigh.push_back(h);edge[k++]=ei[u][v];}
    }
    if(fr[next]>>v&1){nf.push_back(v);indices.push_back(b);}
    int b2=nf.size();out[0]=max(out[0],b2);if(b2>6)return -3;
    int ni=1<<(3*max(0,b-1)),no=1<<(3*max(0,b2-1));
    int nz=1<<k,words=(no+63)/64;U add[8]={};
    for(int z=1;z<nz;z++)add[z]=add[z&(z-1)]|edge[ix(z)];
    vector<array<int,8>> link(ni);
    for(int i=0;i<ni;i++){
      int y[7]={};
      for(int j=1;j<b;j++)y[j]=(i>>(3*(j-1)))&7;
      for(int x=0;x<8;x++){
        y[b]=x;int z=0,j=0;bool ok=true;
        for(int h:neigh){
          int ov=pc(pal[x]&pal[y[h]]);
          if(!ov)z|=1<<j;if(strong&&ov==3){ok=false;break;}++j;
        }
        int id=0;
        for(int t=1;t<b2;t++)
          id|=((y[indices[t]]-y[indices[0]]+8)&7)<<(3*(t-1));
        link[i][x]=ok?8*id+z:-1;
      }
    }
    vector<St> after;
    for(auto &s:now){
      if(chrono::steady_clock::now()>until)return -2;
      vector<Bits> dest(nz,Bits(words));
      for(unsigned j=0;j<s.a.size();j++)for(Q q=s.a[j];q;q&=q-1)
        for(int mv:link[j*64+ix(q)])if(mv>=0){
          int h=mv>>3;dest[mv&7][h/64]|=(Q)1<<(h%64);
        }
      for(int z=0;z<nz;z++){
        U D=s.direct|add[z];int cnt=0;for(auto q:dest[z])cnt+=pc(q);
        if(!cnt){out[2]=D;out[3]=next;return 0;}
        bool skip=false;
        for(auto &x:after)if(x.count<=cnt&&subset(x.a,dest[z])){skip=true;break;}
        if(skip)continue;
        after.erase(remove_if(after.begin(),after.end(),[&](const St&x){
          return cnt<x.count&&subset(dest[z],x.a);}),after.end());
        after.push_back({move(dest[z]),cnt,D});
      }
    }
    now=move(after);out[1]=max(out[1],(int)now.size());front=move(nf);done=next;
  }
  if(now.size()!=1||now[0].a!=Bits(1,1))abort();
  return 1;
}
"""
ptr = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
def ints(a): return np.ascontiguousarray(a,dtype=np.int32)
def rotate(x,j): return ((x<<j)|(x>>(8-j)))&255

# Each cyclic orbit of triples is a restricted source of integer LP
# witnesses. Distinct orbits with the same disjointness graph give
# identical tests, since equality is the only other forbidden overlap.
palettes = {}
for x in [7]+[s for s in range(256) if s.bit_count()==3 and s!=7]:
    pal = [rotate(x,j) for j in range(8)]
    assert len(set(pal))==8
    signature = tuple(j for j in range(8) if not (x&pal[j]))
    if signature not in palettes:
        palettes[signature] = pal
assert all((pal[i]&pal[j]).bit_count()==(pal[0]&pal[(j-i)%8]).bit_count()
           for pal in palettes.values() for i in range(8) for j in range(8))

start = monotonic()
with TemporaryDirectory() as tmp:
    so = str(Path(tmp)/("cyclic.dylib" if sys.platform=="darwin" else "cyclic.so"))
    cc = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    subprocess.run([cc,"-O3","-std=c++17","-fPIC",
                    "-dynamiclib" if sys.platform=="darwin" else "-shared",
                    "-x","c++","-","-o",so],input=src,text=True,check=True)
    lib=ct.CDLL(so)
    lib.check.argtypes=[ptr,ptr,ct.c_int,ptr,ct.c_double]
    solved=0
    for gi,E in enumerate(kernels):
        certified=False
        for strong in (0,1):
            if certified or (strong and not certified):
                break
            for signature,pal in palettes.items():
                if monotonic()-start>265:break
                if len(signature)<3:continue
                out=np.zeros(4,np.int32)
                rc=lib.check(ints(E),ints(pal),strong,out,min(30,270-(monotonic()-start)))
                print("kernel",gi,"palette",pal[0],"disjoint offsets",signature,
                      "status",rc,"width/peak/prefix-direct/prefix-vertices",out.tolist(),
                      "seconds",round(monotonic()-start,1),flush=True)
                if rc==1:
                    certified=True
                    break
        solved+=int(certified)
    print("Previously unresolved kernels now certified:",solved,"/ 2",
          "; largest exhaustive order:",20 if solved==2 else 18,flush=True)
```

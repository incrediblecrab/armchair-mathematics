```python
from collections import Counter, defaultdict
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

start = monotonic()

def polyhedra(n):
    level = [nx.complete_graph(4)]
    for v in range(4, n//2+2):
        groups = defaultdict(list)
        for H in level:
            planar, emb = nx.check_planarity(H)
            assert planar
            for u in H:
                L = list(emb.neighbors_cw_order(u))
                for i,j in combinations(range(len(L)),2):
                    K = H.copy()
                    K.add_edges_from(((u,v),(L[i],v),(L[j],v)))
                    for w in L[i+1:j]:
                        K.remove_edge(u,w)
                        K.add_edge(v,w)
                    key = tuple(sorted((K.degree(x),tuple(sorted(K.degree(y) for y in K[x]))) for x in K))
                    if not any(nx.is_isomorphic(K,F) for F in groups[key]):
                        groups[key].append(K)
        level = [K for g in groups.values() for K in g]
    for H in level:
        planar,emb = nx.check_planarity(H)
        assert planar
        faces = {}
        nf = 0
        for u in H:
            for v in H[u]:
                if (u,v) in faces:
                    continue
                L = emb.traverse_face(u,v)
                assert len(L)==3
                for a,b in zip(L,L[1:]+L[:1]):
                    faces[a,b] = nf
                nf += 1
        G = nx.Graph()
        G.add_edges_from((faces[a,b],faces[b,a]) for a,b in H.edges())
        assert len(G)==n and all(d==3 for _,d in G.degree())
        yield G

# For each partial direct-edge pattern, keep the full set of possible
# frontier triple assignments, modulo simultaneous color permutation.
# If A is contained in B, proving all continuations feasible for A is
# sufficient for B. Compare only prefixes with identical direct flags
# on edges internal to the frontier, so future triangle exclusions agree.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using Q=uint64_t;
using U=uint32_t;
using Bits=vector<Q>;
static int pc(Q x){return __builtin_popcountll(x);}
static int ix(Q x){return __builtin_ctzll(x);}
static int row(Q k,int j){return (k>>(8*j))&255;}
static vector<int> tri;
static vector<Q> types[6];
static unordered_map<Q,int> id[6];
static vector<int> splitAt[6];
static int built=-1;
static void build(int b){
  if(b>5)abort();
  if(built<0){
    for(int x=0;x<256;x++)if(pc(x)==3)tri.push_back(x);
    types[0]={0};id[0][0]=0;splitAt[0]={0};built=0;
  }
  while(built<b){
    int a=built++;
    for(size_t i=0;i<types[a].size();i++)for(int x:tri){
      if((x>>1)&~x&~splitAt[a][i]&127)continue;
      Q k=types[a][i]|((Q)x<<(8*a));
      int j=types[a+1].size();
      if(!id[a+1].emplace(k,j).second)abort();
      types[a+1].push_back(k);
      splitAt[a+1].push_back(splitAt[a][i]|((x^(x>>1))&127));
    }
  }
}
struct Links{
  int b2;
  vector<int> begin;
  vector<unsigned> move;
};
static map<array<int,4>,Links> cache;
static const Links &links(int b,int keep,int retain,int near){
  array<int,4> tag={b,keep,retain,near};
  auto hit=cache.find(tag);if(hit!=cache.end())return hit->second;
  int b2=pc(keep)+retain;build(max(b,b2));
  Links &ln=cache[tag];ln.b2=b2;ln.begin.reserve(types[b].size()+1);
  for(unsigned i=0;i<types[b].size();i++){
    ln.begin.push_back(ln.move.size());
    Q old=types[b][i];
    int sig[8]={};
    for(int h=0;h<b;h++)if(keep>>h&1)
      for(int c=0;c<8;c++)sig[c]=2*sig[c]+((row(old,h)>>c)&1);
    int order[8]={0,1,2,3,4,5,6,7};
    stable_sort(order,order+8,[&](int a,int d){return sig[a]>sig[d];});
    int block[8]={},offset[8]={},ng=0;
    for(int j=0;j<8;j++){
      if(j==0||sig[order[j]]!=sig[order[j-1]])offset[ng++]=j;
      block[ng-1]|=1<<order[j];
    }
    Q base=0;int t=0;
    for(int h=0;h<b;h++)if(keep>>h&1){
      int y=0;
      for(int j=0;j<8;j++)y|=((row(old,h)>>order[j])&1)<<j;
      base|=(Q)y<<(8*t++);
    }
    unsigned moves[56];int nm=0;
    for(int x:tri){
      if((x>>1)&~x&~splitAt[b][i]&127)continue;
      int z=0,j=0;bool ok=true;
      for(int h=0;h<b;h++)if(near>>h&1){
        int y=row(old,h);if(y==x){ok=false;break;}
        if(!(x&y))z|=1<<j;
        ++j;
      }
      if(!ok)continue;
      Q k=base;
      if(retain){
        int y=0;
        for(int g=0;g<ng;g++)y|=((1<<pc(x&block[g]))-1)<<offset[g];
        k|=(Q)y<<(8*t);
      }
      auto it=id[b2].find(k);if(it==id[b2].end())abort();
      moves[nm++]=((unsigned)it->second<<3)|z;
    }
    sort(moves,moves+nm);
    ln.move.insert(ln.move.end(),moves,unique(moves,moves+nm));
  }
  ln.begin.push_back(ln.move.size());return ln;
}
struct State{Bits a;int count;U direct;};
static bool subset(const Bits&a,const Bits&b){
  for(size_t i=0;i<a.size();i++)if(a[i]&~b[i])return false;
  return true;
}
extern "C" int check(int n,int m,const int*edges,int*out,double seconds){
  auto until=chrono::steady_clock::now()+chrono::milliseconds((int)(1000*seconds));
  U adj[20]={},ei[20][20]={};vector<U> triangles;
  for(int i=0;i<m;i++){
    int u=edges[2*i],v=edges[2*i+1];
    adj[u]|=1u<<v;adj[v]|=1u<<u;ei[u][v]=ei[v][u]=1u<<i;
  }
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
    if(ei[i][j]&&ei[j][k]&&ei[k][i])triangles.push_back(ei[i][j]|ei[j][k]|ei[k][i]);
  U all=(1u<<n)-1;
  vector<U> nb(all+1),fr(all+1);vector<Q> cost(all+1);vector<int> last(all+1);
  for(U s=1;s<=all;s++)nb[s]=nb[s&(s-1)]|adj[ix(s)];
  for(U s=1;s<=all;s++){
    fr[s]=s&nb[all^s];Q best=~(Q)0;
    for(U q=s;q;q&=q-1){
      int v=ix(q);U prev=s^(1u<<v);
      Q x=cost[prev]+(Q(1)<<(4*pc(fr[prev])))*(1+pc(adj[v]&prev));
      if(x<best){best=x;last[s]=v;}
    }
    cost[s]=best;
  }
  vector<int> order;
  for(U s=all;s;s^=1u<<last[s])order.push_back(last[s]);
  reverse(order.begin(),order.end());
  U done=0;vector<int> front;
  vector<State> now={State{Bits(1,1),1,0}};
  for(int v:order){
    if(chrono::steady_clock::now()>until)return -2;
    U next=done|(1u<<v);
    int b=front.size(),keep=0,near=0,k=0;U edge[3],inside=0;
    vector<int> nextfront;
    for(int j=0;j<b;j++){
      int u=front[j];
      if(fr[next]>>u&1){keep|=1<<j;nextfront.push_back(u);}
      if(adj[v]>>u&1){near|=1<<j;edge[k++]=ei[u][v];}
    }
    int retain=(fr[next]>>v)&1;
    if(retain)nextfront.push_back(v);
    for(int u:nextfront)for(int w:nextfront)inside|=ei[u][w];
    int b2=nextfront.size();out[0]=max(out[0],b2);
    if(b2>5)return -3;
    const auto &ln=links(b,keep,retain,near);
    int nz=1<<k,words=(types[b2].size()+63)/64;U add[8]={};
    for(int z=1;z<nz;z++)add[z]=add[z&(z-1)]|edge[ix(z)];
    map<U,vector<State>> groups;
    for(const State &s:now){
      if(chrono::steady_clock::now()>until)return -2;
      vector<Bits> dest(nz,Bits(words));
      for(unsigned j=0;j<s.a.size();j++)for(Q w=s.a[j];w;w&=w-1){
        int i=64*j+ix(w);
        for(int e=ln.begin[i];e<ln.begin[i+1];e++){
          unsigned mv=ln.move[e],h=mv>>3;
          dest[mv&7][h/64]|=(Q)1<<(h%64);
        }
      }
      for(int z=0;z<nz;z++){
        U D=s.direct|add[z];bool invalid=false;
        for(U t:triangles)if((D&t)==t){invalid=true;break;}
        if(invalid)continue;
        int cnt=0;for(auto w:dest[z])cnt+=pc(w);
        if(!cnt){out[2]=D;out[3]=next;return 0;}
        auto &g=groups[D&inside];bool discard=false;
        for(auto &x:g)if(x.count<=cnt&&subset(x.a,dest[z])){discard=true;break;}
        if(discard)continue;
        g.erase(remove_if(g.begin(),g.end(),[&](const State &x){
          return cnt<x.count&&subset(dest[z],x.a);}),g.end());
        g.push_back({move(dest[z]),cnt,D});
      }
    }
    now.clear();
    for(auto &p:groups)for(auto &x:p.second)now.push_back(move(x));
    out[1]=max(out[1],(int)now.size());
    done=next;front=move(nextfront);
  }
  if(now.size()!=1||now[0].a!=Bits(1,1))abort();
  return 1;
}
"""
ptr = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
with TemporaryDirectory() as tmp:
    so = str(Path(tmp)/("frontier.dylib" if sys.platform=="darwin" else "frontier.so"))
    cc = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    subprocess.run([cc,"-O3","-std=c++17","-fPIC","-dynamiclib" if sys.platform=="darwin"
                    else "-shared","-x","c++","-","-o",so],input=src,text=True,check=True)
    lib=ct.CDLL(so)
    lib.check.argtypes=[ct.c_int,ct.c_int,ptr,ptr,ct.c_double]
    stats=Counter()
    unresolved=[]
    for n in (14,16):
        graphs=list(polyhedra(n))
        assert len(graphs)=={14:50,16:233}[n]
        for j,G in enumerate(graphs):
            if monotonic()-start>273:
                break
            edges=np.array(sorted(tuple(sorted(e)) for e in G.edges()),dtype=np.int32)
            info=np.zeros(4,dtype=np.int32)
            rc=lib.check(n,len(edges),edges,info,min(8,275-(monotonic()-start)))
            stats[n,rc]+=1
            if rc!=1:
                unresolved.append((n,j,rc,int(info[2]),int(info[3])))
                if len(unresolved)<=3:
                    print("Unresolved (NOT fractional failures)",n,j,rc,info.tolist(),
                          "edges",edges.tolist(),flush=True)
            if (j+1)%50==0 or j+1==len(graphs):
                print("order",n,"processed",j+1,"statuses",dict(stats),
                      "frontier width/peak antichain last kernel",info[:2].tolist(),
                      "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>273:
            break
    print("Final status counts (1=all patterns certified):",dict(stats),
          "first unresolved",unresolved[:15],flush=True)
```

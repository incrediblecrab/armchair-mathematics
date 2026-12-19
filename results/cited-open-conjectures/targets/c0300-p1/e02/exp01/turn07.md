```python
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
for E in kernels:
    G = nx.Graph(E)
    assert len(G)==20 and len(E)==30 and set(dict(G.degree()).values())=={3}
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())

# Use all 56 triples again. Restrict only the number of distinct triples
# occurring *simultaneously on the current frontier*, not the global palette.
# At introduction we try even a fresh triple, and apply the cap only after
# forgetting vertices. A pass proves the unrestricted feasibility statement.
# Both simple kernels are triangle-free, so an arbitrary length-3 path may
# first be shortened to length 1, then restored with disjoint endpoint sets.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using Q=uint64_t;using U=uint32_t;using Bits=vector<Q>;
static int pc(Q x){return __builtin_popcountll(x);}
static int ix(Q x){return __builtin_ctzll(x);}
static int row(Q k,int j){return (k>>(8*j))&255;}
struct Types{
  vector<Q> seq;vector<int> split;unordered_map<Q,int> id;
};
struct Links{vector<int> begin;vector<U> moves;};
struct St{Bits a;int count;U direct;};
static bool sub(const Bits&a,const Bits&b){
  for(unsigned i=0;i<a.size();i++)if(a[i]&~b[i])return false;
  return true;
}
extern "C" int check(const int *edges,int cap,int *out,double seconds){
  constexpr int n=20,m=30;constexpr U all=(1u<<n)-1;
  auto until=chrono::steady_clock::now()+chrono::milliseconds((int)(1000*seconds));
  U adj[n]={},ei[n][n]={};
  for(int j=0;j<m;j++){
    int u=edges[2*j],v=edges[2*j+1];adj[u]|=1u<<v;adj[v]|=1u<<u;
    ei[u][v]=ei[v][u]=1u<<j;
  }
  vector<int>ord;
  {
    vector<U> nb(all+1),fr(all+1);vector<Q>cost(all+1);vector<int>last(all+1);
    for(U s=1;s<=all;s++)nb[s]=nb[s&(s-1)]|adj[ix(s)];
    for(U s=1;s<=all;s++){
      fr[s]=s&nb[all^s];Q best=~(Q)0;
      for(U q=s;q;q&=q-1){
        int v=ix(q);U p=s^(1u<<v);
        Q c=cost[p]+(Q(1)<<(4*min(pc(fr[p]),12)))*(1+pc(s&adj[v]));
        if(c<best){best=c;last[s]=v;}
      }
      cost[s]=best;
    }
    for(U s=all;s;s^=1u<<last[s])ord.push_back(last[s]);
    reverse(ord.begin(),ord.end());
  }
  int width=0;U done=0;
  for(int v:ord){
    done|=1u<<v;int b=0;
    for(U q=done;q;q&=q-1)b+=!!(adj[ix(q)]&(all^done));
    width=max(width,b);
  }
  out[0]=width;if(width>6)return -3;
  vector<int>tri;
  for(int x=0;x<256;x++)if(pc(x)==3)tri.push_back(x);
  vector<Types>T(width+1);
  T[0].seq={0};T[0].split={0};T[0].id[0]=0;
  for(int b=0;b<width;b++){
    Types &a=T[b],&h=T[b+1];
    for(unsigned i=0;i<a.seq.size();i++){
      Q old=a.seq[i];bool seen[256]={};int distinct=0;
      for(int j=0;j<b;j++){int y=row(old,j);if(!seen[y]){distinct++;seen[y]=true;}}
      for(int x:tri){
        if(((x>>1)&~x&~a.split[i]&127)||(distinct==cap&&!seen[x]))continue;
        Q k=old|((Q)x<<(8*b));
        if(!h.id.emplace(k,h.seq.size()).second)abort();
        h.seq.push_back(k);h.split.push_back(a.split[i]|((x^(x>>1))&127));
      }
    }
  }
  out[1]=T[width].seq.size();
  map<array<int,4>,Links> cache;
  vector<int>front;done=0;vector<St>now={St{Bits(1,1),1,0}};
  for(int v:ord){
    U next=done|(1u<<v),rest=all^next,ed[3];int b=front.size(),k=0,keep=0,near=0;
    vector<int>nf;
    for(int h=0;h<b;h++){
      int u=front[h];
      if(adj[u]&rest){keep|=1<<h;nf.push_back(u);}
      if(adj[u]>>v&1){near|=1<<h;ed[k++]=ei[u][v];}
    }
    int retain=!!(adj[v]&rest);if(retain)nf.push_back(v);
    int b2=nf.size(),nz=1<<k,words=(T[b2].seq.size()+63)/64;U add[8]={};
    for(int z=1;z<nz;z++)add[z]=add[z&(z-1)]|ed[ix(z)];
    array<int,4>tag={b,keep,retain,near};
    if(!cache.count(tag)){
      auto &g=cache[tag];
      for(unsigned i=0;i<T[b].seq.size();i++){
        if((i&4095)==0&&chrono::steady_clock::now()>until)return -2;
        g.begin.push_back(g.moves.size());
        Q old=T[b].seq[i],base=0;int sig[8]={},horder[8]={0,1,2,3,4,5,6,7};
        for(int h=0;h<b;h++)if(keep>>h&1)
          for(int c=0;c<8;c++)sig[c]=2*sig[c]+((row(old,h)>>c)&1);
        stable_sort(horder,horder+8,[&](int a,int d){return sig[a]>sig[d];});
        int ng=0,block[8]={},off[8]={},t=0;
        for(int j=0;j<8;j++){
          if(!j||sig[horder[j]]!=sig[horder[j-1]])off[ng++]=j;
          block[ng-1]|=1<<horder[j];
        }
        for(int h=0;h<b;h++)if(keep>>h&1){
          for(int j=0;j<8;j++)base|=((old>>(8*h+horder[j]))&1)<<(8*t+j);
          ++t;
        }
        U mv[56];int nm=0;
        for(int x:tri){
          if((x>>1)&~x&~T[b].split[i]&127)continue;
          int z=0,j=0;
          for(int h=0;h<b;h++)if(near>>h&1){if(!(row(old,h)&x))z|=1<<j;++j;}
          Q key=base;
          if(retain){
            int y=0;
            for(int j=0;j<ng;j++)y|=((1<<pc(x&block[j]))-1)<<off[j];
            key|=(Q)y<<(8*t);
          }
          auto it=T[b2].id.find(key);
          if(it!=T[b2].id.end())mv[nm++]=((U)it->second<<3)|z;
        }
        sort(mv,mv+nm);g.moves.insert(g.moves.end(),mv,unique(mv,mv+nm));
      }
      g.begin.push_back(g.moves.size());
    }
    const auto &g=cache[tag];vector<St>after;
    for(const auto &s:now){
      if(chrono::steady_clock::now()>until)return -2;
      vector<Bits>dest(nz,Bits(words));
      for(unsigned j=0;j<s.a.size();j++)for(Q p=s.a[j];p;p&=p-1){
        int i=j*64+ix(p);
        for(int e=g.begin[i];e<g.begin[i+1];e++){
          U mv=g.moves[e],h=mv>>3;dest[mv&7][h/64]|=(Q)1<<(h%64);
        }
      }
      for(int z=0;z<nz;z++){
        U D=s.direct|add[z];int cnt=0;for(Q p:dest[z])cnt+=pc(p);
        if(!cnt){out[3]=D;out[4]=next;return 0;}
        bool skip=false;
        for(auto &x:after)if(x.count<=cnt&&sub(x.a,dest[z])){skip=true;break;}
        if(skip)continue;
        after.erase(remove_if(after.begin(),after.end(),[&](const St&x){
          return cnt<x.count&&sub(dest[z],x.a);}),after.end());
        after.push_back({move(dest[z]),cnt,D});
      }
    }
    out[2]=max(out[2],(int)after.size());now=move(after);front=move(nf);done=next;
  }
  if(now.size()!=1||now[0].a!=Bits(1,1))abort();
  return 1;
}
"""
ptr = np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
start=monotonic()
with TemporaryDirectory() as tmp:
    so=str(Path(tmp)/("cap.dylib" if sys.platform=="darwin" else "cap.so"))
    cc=shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    subprocess.run([cc,"-O3","-std=c++17","-fPIC","-dynamiclib" if sys.platform=="darwin"
                    else "-shared","-x","c++","-","-o",so],input=src,text=True,check=True)
    lib=ct.CDLL(so)
    lib.check.argtypes=[ptr,ct.c_int,ptr,ct.c_double]
    solved=set()
    for cap in (3,4,5):
        for j,E in enumerate(kernels):
            if j in solved:continue
            remaining=270-(monotonic()-start)
            if remaining<1:break
            out=np.zeros(5,np.int32)
            rc=lib.check(np.array(E,np.int32),cap,out,min(remaining,60))
            print("kernel",j,"cap",cap,"status",rc,"width/types/peak/direct-mask/vertex-mask",
                  out.tolist(),"seconds",round(monotonic()-start,1),flush=True)
            if rc==1:solved.add(j)
        if len(solved)==2:break
    print("Newly certified",len(solved),"of 2; largest exhaustive branch order",
          20 if len(solved)==2 else 18,flush=True)
```

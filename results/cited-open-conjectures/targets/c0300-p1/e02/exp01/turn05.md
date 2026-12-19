```python
from collections import Counter
from itertools import product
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
deadline = start + 275

# Check integral gluing, including the interior overlap 1 (not just
# fractional interpolation of the corners). A length-3 path added to each
# side of a 2-edge cut ensures that the two port triples overlap in <=2.
triples = [x for x in range(256) if x.bit_count() == 3]
def compatible(direct, x, y):
    t = (x & y).bit_count()
    return t == 0 if direct else 1 <= t <= 2

glue = 0
for s,t,h,k in product(range(3),range(3),range(2),range(2)):
    a = 7
    b = next(x for x in triples if (x&a).bit_count()==s)
    assert any((c&e).bit_count()==t and compatible(h,a,c) and compatible(k,b,e)
               for c in triples for e in triples)
    glue += 1
reach = {7}
for length in range(1,6):
    reach = {x for x in triples if any(not x&y for y in reach)}
    assert reach == {x for x in triples if
                     ((x&7)==0 if length==1 else
                      (x&7).bit_count()>=1 if length==2 else
                      (x&7).bit_count()<=2 if length==3 else True)}
print("Integral gluing:",glue,"of 36; all path relations verified",flush=True)

# Generate simple plane triangulations as rotation systems. A minimum
# degree vertex has degree <=5. In its cyclic link the exterior chords
# are noncrossing: some link vertex is incident to no chord (an ear of
# a triangulated polygon). Contract the edge to that neighbor. The
# reverse split therefore needs to create a minimum-degree vertex only.
def children(R):
    n = len(R)
    for u,L in enumerate(R):
        for i in range(len(L)):
            link = L[i:]+L[:i]
            for t in range(1,min(4,len(L))):
                a,b = link[0],link[t]
                d = t+2
                if len(L)-t+2 < d:
                    continue
                if any(len(row)+(v==a or v==b)<d
                       for v,row in enumerate(R) if v!=u):
                    continue
                S = list(R)
                S[u] = (a,n)+link[t:]
                S.append((u,)+link[:t+1])
                for v in link[1:t]:
                    p = R[v].index(u)
                    S[v] = R[v][:p]+(n,)+R[v][p+1:]
                for v,offset in ((a,0),(b,1)):
                    p = R[v].index(u)+offset
                    S[v] = R[v][:p]+(n,)+R[v][p:]
                yield tuple(S)

def canonical(R):
    n = len(R)
    deg = [len(L) for L in R]
    signatures = [(deg[u],tuple(sorted(deg[v] for v in L))) for u,L in enumerate(R)]
    least = min(signatures)
    best = None
    for u,sig in enumerate(signatures):
        if sig != least:
            continue
        for anchor in R[u]:
            if deg[anchor]!=sig[1][0]:
                continue
            for sign in (-1,1):
                ids = [-1]*n
                ids[u] = 0
                todo = [(u,anchor)]
                code = bytearray()
                for v,first in todo:
                    L = R[v]
                    i = L.index(first)
                    code.append(len(L))
                    for _ in L:
                        w = L[i]
                        if ids[w]<0:
                            ids[w] = len(todo)
                            todo.append((w,v))
                        code.append(ids[w])
                        i = (i+sign)%len(L)
                if best is None or code<best:
                    best = code
    return bytes(best)

def dual_edges(R):
    face = {}
    k = 0
    for u,L in enumerate(R):
        for i,v in enumerate(L):
            if (v,u) in face:
                continue
            w = L[(i+1)%len(L)]
            assert R[w][(R[w].index(u)+1)%len(R[w])]==v
            assert R[v][(R[v].index(w)+1)%len(R[v])]==u
            for e in ((v,u),(u,w),(w,v)):
                assert e not in face
                face[e] = k
            k += 1
    E = sorted(tuple(sorted((face[u,v],face[v,u])))
               for u,L in enumerate(R) for v in L if u<v)
    assert len(set(E))==len(E)==3*k//2 and k==2*len(R)-4
    return E

# Exact frontier enumeration of the integer branch-atom witnesses.
# Track all feasible frontier assignments for each direct-edge prefix.
# A smaller set of feasible assignments dominates a larger one when
# their frontier direct flags agree. Only the smaller one needs testing.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using Q=uint64_t;using Bits=vector<Q>;
static int pc(Q x){return __builtin_popcountll(x);}
static int ix(Q x){return __builtin_ctzll(x);}
static vector<int> triples,split[6];
static vector<Q> type[6];
static unordered_map<Q,int> id[6];
static int built=-1;
static void build(int b){
  if(b>5)abort();
  if(built<0){for(int x=0;x<256;x++)if(pc(x)==3)triples.push_back(x);
    id[0][0]=0;type[0]={0};split[0]={0};built=0;}
  while(built<b){
    int a=built++;
    for(unsigned i=0;i<type[a].size();i++)for(int x:triples){
      if((x>>1)&~x&~split[a][i]&127)continue;
      Q k=type[a][i]|((Q)x<<(8*a));
      if(!id[a+1].emplace(k,type[a+1].size()).second)abort();
      type[a+1].push_back(k);split[a+1].push_back(split[a][i]|((x^(x>>1))&127));
    }
  }
}
struct Links{vector<int> begin;vector<U> moves;};
static map<array<int,4>,Links> cache;
static size_t stored=0;
static const Links &links(int b,int keep,int retain,int near){
  array<int,4>tag={b,keep,retain,near};auto it=cache.find(tag);
  if(it!=cache.end())return it->second;
  if(stored>160000000){cache.clear();stored=0;}
  int b2=pc(keep)+retain;build(max(b,b2));
  auto &g=cache[tag];
  for(unsigned i=0;i<type[b].size();i++){
    g.begin.push_back(g.moves.size());
    Q old=type[b][i];int sig[8]={};
    for(int h=0;h<b;h++)if(keep>>h&1)
      for(int c=0;c<8;c++)sig[c]=2*sig[c]+((old>>(8*h+c))&1);
    int order[8]={0,1,2,3,4,5,6,7};
    stable_sort(order,order+8,[&](int a,int d){return sig[a]>sig[d];});
    int block[8]={},offset[8]={},ng=0;
    for(int j=0;j<8;j++){
      if(j==0||sig[order[j]]!=sig[order[j-1]])offset[ng++]=j;
      block[ng-1]|=1<<order[j];
    }
    Q base=0;int t=0;
    for(int h=0;h<b;h++)if(keep>>h&1){
      for(int j=0;j<8;j++)base|=((old>>(8*h+order[j]))&1)<<(8*t+j);
      ++t;
    }
    U mv[56];int nm=0;
    for(int x:triples){
      if((x>>1)&~x&~split[b][i]&127)continue;
      int z=0,j=0;bool ok=true;
      for(int h=0;h<b;h++)if(near>>h&1){
        int y=(old>>(8*h))&255;if(y==x){ok=false;break;}
        if(!(y&x))z|=1<<j;++j;
      }
      if(!ok)continue;
      Q k=base;
      if(retain){
        int a=0;
        for(int j=0;j<ng;j++)a|=((1<<pc(x&block[j]))-1)<<offset[j];
        k|=(Q)a<<(8*t);
      }
      auto it=id[b2].find(k);if(it==id[b2].end())abort();
      mv[nm++]=((U)it->second<<3)|z;
    }
    sort(mv,mv+nm);g.moves.insert(g.moves.end(),mv,unique(mv,mv+nm));
  }
  g.begin.push_back(g.moves.size());
  stored+=sizeof(U)*g.moves.capacity()+sizeof(int)*g.begin.capacity();return g;
}
static U adj[24],all;
static vector<int> ord;
static unordered_set<U> dead;
static int budget;
static bool layout(U s,U front,int width){
  if(s==all)return true;
  if(--budget<0||dead.count(s))return false;
  struct Opt{int key,v;U f;};Opt opt[24];int no=0;
  for(U q=all^s;q;q&=q-1){
    int v=ix(q);U bit=1u<<v,rest=all^(s|bit),f=front;
    if(adj[v]&rest)f|=bit;
    for(U p=adj[v]&front;p;p&=p-1)if(!(adj[ix(p)]&rest))f&=~(p&-p);
    if(pc(f)>width)continue;
    int key=100*pc(f)-10*pc(adj[v]&s)+v;
    opt[no++]={key,v,f};
  }
  sort(opt,opt+no,[](const Opt&a,const Opt&b){return a.key<b.key;});
  for(int j=0;j<no&&budget>0;j++){
    ord.push_back(opt[j].v);
    if(layout(s|(1u<<opt[j].v),opt[j].f,width))return true;
    ord.pop_back();
  }
  if(budget>0)dead.insert(s);return false;
}
struct St{Bits a;int count;U direct;};
static bool sub(const Bits&a,const Bits&b){
  for(unsigned j=0;j<a.size();j++)if(a[j]&~b[j])return false;return true;
}
extern "C" int check(int n,int m,const int*edges,int*out,double seconds){
  if(n>20||m>30)abort();
  auto until=chrono::steady_clock::now()+chrono::milliseconds((int)(seconds*1000));
  fill(adj,adj+n,0);U ei[24][24]={};vector<U> tri;
  for(int i=0;i<m;i++){
    int u=edges[2*i],v=edges[2*i+1];adj[u]|=1u<<v;adj[v]|=1u<<u;
    ei[u][v]=ei[v][u]=1u<<i;
  }
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
    if(ei[i][j]&&ei[j][k]&&ei[k][i])tri.push_back(ei[i][j]|ei[j][k]|ei[k][i]);
  all=(1u<<n)-1;
  for(int w=3;w<=5;w++){
    dead.clear();ord.clear();budget=(w==3?400:w==4?4500:80000);
    if(layout(0,0,w))break;
  }
  if((int)ord.size()!=n)return -3;
  U done=0;vector<int>front;vector<St> now={St{Bits(1,1),1,0}};
  for(int v:ord){
    U next=done|(1u<<v),inside=0,edge[3];
    int b=front.size(),near=0,keep=0,k=0;vector<int>nf;
    for(int j=0;j<b;j++){
      int u=front[j];
      if(adj[u]&(all^next)){keep|=1<<j;nf.push_back(u);}
      if(adj[v]>>u&1){near|=1<<j;edge[k++]=ei[u][v];}
    }
    int retain=(adj[v]&(all^next))!=0;if(retain)nf.push_back(v);
    for(int u:nf)for(int w:nf)inside|=ei[u][w];
    int b2=nf.size();out[0]=max(out[0],b2);
    auto &g=links(b,keep,retain,near);
    int nz=1<<k,words=(type[b2].size()+63)/64;U add[8]={};
    for(int z=1;z<nz;z++)add[z]=add[z&(z-1)]|edge[ix(z)];
    map<U,vector<St>>groups;
    for(auto &s:now){
      if(chrono::steady_clock::now()>until)return -2;
      vector<Bits> dest(nz,Bits(words));
      for(unsigned j=0;j<s.a.size();j++)for(Q p=s.a[j];p;p&=p-1){
        int i=j*64+ix(p);
        for(int e=g.begin[i];e<g.begin[i+1];e++){
          U mv=g.moves[e],h=mv>>3;dest[mv&7][h/64]|=(Q)1<<(h%64);
        }
      }
      for(int z=0;z<nz;z++){
        U D=s.direct|add[z];bool invalid=false;
        for(U t:tri)if((D&t)==t){invalid=true;break;}
        if(invalid)continue;
        int cnt=0;for(Q p:dest[z])cnt+=pc(p);
        if(!cnt){out[2]=D;out[3]=next;return 0;}
        auto &group=groups[D&inside];bool skip=false;
        for(auto &x:group)if(x.count<=cnt&&sub(x.a,dest[z])){skip=true;break;}
        if(skip)continue;
        group.erase(remove_if(group.begin(),group.end(),[&](const St&x){
          return cnt<x.count&&sub(dest[z],x.a);}),group.end());
        group.push_back({move(dest[z]),cnt,D});
      }
    }
    now.clear();for(auto &p:groups)for(auto &x:p.second)now.push_back(move(x));
    out[1]=max(out[1],(int)now.size());front=move(nf);done=next;
  }
  if(now.size()!=1||now[0].a!=Bits(1,1))abort();
  return 1;
}
"""
ptr = np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
counts = {4:1,6:1,8:2,10:5,12:14,14:50,16:233,18:1249,20:7595}
planar,emb = nx.check_planarity(nx.complete_graph(4))
level = [tuple(tuple(emb.neighbors_cw_order(u)) for u in range(4))]
complete = 2
try:
    with TemporaryDirectory() as tmp:
        so = str(Path(tmp)/("frontier.dylib" if sys.platform=="darwin" else "frontier.so"))
        cc = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
        subprocess.run([cc,"-O3","-std=c++17","-fPIC",
                        "-dynamiclib" if sys.platform=="darwin" else "-shared",
                        "-x","c++","-","-o",so],input=src,text=True,check=True)
        lib = ct.CDLL(so)
        lib.check.argtypes = [ct.c_int,ct.c_int,ptr,ptr,ct.c_double]
        for n,expected in counts.items():
            if n>4:
                unique = {}
                for R in level:
                    if monotonic()>deadline: raise TimeoutError
                    for S in children(R):
                        key = canonical(S)
                        if key not in unique:
                            unique[key] = S
                level = list(unique.values())
            assert len(level)==expected,(n,len(level),expected)
            print("Generated all",len(level),"polyhedral kernels at order",n,flush=True)
            st = Counter()
            for j,R in enumerate(level):
                remaining = deadline-monotonic()
                if remaining<0.1: raise TimeoutError
                E = np.array(dual_edges(R),np.int32)
                out = np.zeros(4,np.int32)
                rc = lib.check(n,len(E),E,out,min(12,remaining))
                st[rc] += 1
                if rc!=1 and st[rc]<=3:
                    print("UNRESOLVED, not fractional failure:",n,j,rc,
                          out.tolist(),E.tolist(),flush=True)
                if (j+1)%1000==0:
                    print("Progress",n,j+1,dict(st),"seconds",round(monotonic()-start),flush=True)
            print("Completed polyhedral tests:",n,dict(st),"seconds",round(monotonic()-start),flush=True)
            if st[1]!=expected:
                break
            complete = n
except TimeoutError:
    print("Partial order excluded.",flush=True)
print("All actual expansions certified by integral LP witnesses through branch order",complete,flush=True)
```

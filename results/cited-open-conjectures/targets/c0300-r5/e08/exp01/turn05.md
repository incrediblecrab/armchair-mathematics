```python
import ctypes as ct
import subprocess
import tempfile
import time
from collections import Counter
from itertools import combinations
from pathlib import Path
import networkx as nx

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
using U=uint64_t;
using D=std::array<U,48>;
static int n,masks[56],ans[48],budget;
static U adj[48],all,active,tab[7][256];
static int ix(U a){return __builtin_ctzll(a);}
static int pc(U a){return __builtin_popcountll(a);}
static U image(U a){
 U x=0; for(int k=0;k<7;k++,a>>=8)x|=tab[k][a&255];return x;
}
static bool dfs(D &d,U q){
 if(--budget<0)return false;
 while(q){
  int i=ix(q);q&=q-1;U allow=image(d[i]);
  for(U b=active&adj[i];b;b&=b-1){
   int j=ix(b);U a=d[j]&allow;
   if(!a)return false;
   if(a!=d[j]){d[j]=a;q|=U(1)<<j;}
  }
 }
 int best=-1,size=57,pressure=-1;
 for(U a=active;a;a&=a-1){
  int i=ix(a),s=pc(d[i]);if(s<=1||s>size)continue;
  int p=0;for(U b=active&adj[i];b;b&=b-1)p+=56-pc(d[ix(b)]);
  if(s<size||p>pressure){best=i;size=s;pressure=p;}
 }
 if(best<0){
  for(U a=active;a;a&=a-1){int i=ix(a);ans[i]=masks[ix(d[i])];}
  return true;
 }
 std::array<std::pair<int,int>,56> rank;int k=0;
 for(U a=d[best];a;a&=a-1){
  int i=ix(a),s=0;U allow=tab[i/8][1<<(i%8)];
  for(U b=adj[best]&active;b;b&=b-1)s+=pc(allow&d[ix(b)]);
  rank[k++]={-s,i};
 }
 std::sort(rank.begin(),rank.begin()+k);
 for(int j=0;j<k&&budget>0;j++){
  D e=d;e[best]=U(1)<<rank[j].second;
  if(dfs(e,U(1)<<best))return true;
 }
 return false;
}
extern "C" void init(){
 int k=0;for(int i=0;i<256;i++)if(pc(i)==3)masks[k++]=i;
 all=(U(1)<<56)-1;
 for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(masks[i]&masks[j]))
  tab[i/8][1<<(i%8)]|=U(1)<<j;
 for(int k=0;k<7;k++)for(int i=1;i<256;i++)
  tab[k][i]=tab[k][i&-i]|tab[k][i&(i-1)];
}
extern "C" void graph(int N,const U *g){n=N;std::copy(g,g+n,adj);}
extern "C" int parent(int *out){
 active=(U(1)<<n)-1;D d;d.fill(all);int j=ix(adj[0]);
 for(int i=0;i<56;i++){
  if(masks[i]==7)d[0]=U(1)<<i;
  if(masks[i]==56)d[j]=U(1)<<i;
 }
 budget=20000;
 if(!dfs(d,1|(U(1)<<j)))return 0;
 std::copy(ans,ans+n,out);return 1;
}
static bool half(int v,const int *p,const int *c,int lim,int *out){
 active=(U(1)<<n)-1;active&=~(U(1)<<v);
 D d;d.fill(all);U q=0;
 for(int i=0;i<3;i++){
  active&=~(U(1)<<p[i]);U keep=0;
  for(int j=0;j<56;j++)if(!(c[i]&masks[j]))keep|=U(1)<<j;
  for(U b=adj[p[i]];b;b&=b-1){int j=ix(b);d[j]&=keep;q|=U(1)<<j;}
 }
 for(U a=active;a;a&=a-1)if(!d[ix(a)])return false;
 budget=lim;if(!dfs(d,q&active))return false;
 for(int i=0;i<n;i++)out[i]=(active>>i&1)?ans[i]:0;
 for(int i=0;i<3;i++)out[p[i]]=c[i];
 return true;
}
static void groups(int maj,const int *t,int *c){
 int k=!!maj;
 for(int i=0;i<3;i++){
  c[i]=(maj>>i)&1;
  for(int j=0;j<t[i];j++)c[i]|=1<<(k++);
 }
}
extern "C" int patch(int v,int lim,int *out){
 int p[3],k=0,need=0;
 for(U a=adj[v];a;a&=a-1)p[k++]=ix(a);
 for(int i=0;i<3;i++)for(int j=0;j<i;j++)
  if((adj[p[i]]&adj[p[j]])&~(U(1)<<v))need|=(1<<i)|(1<<j);
 int c[3],a[48],b[48];
 if(need){
  for(int m:{7,need}){
   int t[3];for(int i=0;i<3;i++)t[i]=3-((m>>i)&1);
   groups(m,t,c);
   if(half(v,p,c,lim,a)){
    for(int i=0;i<n;i++)out[i]=a[i]*257;
    return 2;
   }
  }
 }else{
  for(int dev=0;dev<=5;dev++)
   for(int i=0;i<=5;i++)for(int j=0;j<=5;j++){
    int t[3]={i,j,7-i-j};if(t[2]<0||t[2]>5)continue;
    int high=std::max({i,j,t[2]}),low=std::min({i,j,t[2]});
    if(high-low!=dev)continue;
    groups(7,t,c);if(!half(v,p,c,lim,a))continue;
    int u[3]={5-i,5-j,5-t[2]};groups(0,u,c);
    if(!half(v,p,c,lim,b))continue;
    for(int k=0;k<n;k++)out[k]=a[k]|(b[k]<<8);
    return 1;
   }
 }
 return 0;
}
'''

def ring(L):
    G=nx.Graph()
    for i in range(L):
        G.add_edges_from(((i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)))
    return G

def canon(G):
    ok,E=nx.check_planarity(G)
    assert ok
    n=len(G)
    rot=[tuple(E.neighbors_cw_order(i)) for i in range(n)]
    seen=set()
    faces=[E.traverse_face(i,j,seen) for i in range(n) for j in rot[i] if (i,j) not in seen]
    sig=[[] for _ in range(n)]
    for f in faces:
        for i in f:sig[i].append(len(f))
    def colors(seq):
        ids={x:i for i,x in enumerate(sorted(set(seq)))}
        return [ids[x] for x in seq]
    col=colors([tuple(sorted(t)) for t in sig])
    while True:
        new=colors([(col[i],tuple(sorted(col[j] for j in rot[i]))) for i in range(n)])
        if new==col:break
        col=new
    counts=Counter(col);rare=min(counts,key=lambda x:(counts[x],x))
    best,orders=None,[]
    for r in range(n):
        if col[r]!=rare:continue
        for first in rot[r]:
            for s in (-1,1):
                order,lab,pre,code=[r],[-1]*n,[-1]*n,bytearray()
                lab[r],pre[r]=0,first
                for a in order:
                    ns=rot[a];k=ns.index(pre[a])
                    for j in (k,(k+s)%3,(k-s)%3):
                        b=ns[j]
                        if lab[b]<0:
                            lab[b],pre[b]=len(order),a;order.append(b)
                        code.append(lab[b])
                key=bytes(code)
                if best is None or key<best:best,orders=key,[order]
                elif key==best:orders.append(order)
    inv=[orders[0].index(i) for i in range(n)]
    return best,[tuple(o[j] for j in inv) for o in orders],faces

def edge(a,b):
    return (a,b) if a<b else (b,a)

def children(G,aut,faces,h):
    pool=set()
    for f in faces:
        pool.update(tuple(sorted(x)) for x in combinations(
            [edge(f[i-1],f[i]) for i in range(len(f))],h))
    while pool:
        x=min(pool)
        pool.difference_update(tuple(sorted(edge(p[a],p[b]) for a,b in x)) for p in aut)
        n,H=len(G),G.copy()
        for j,(a,b) in enumerate(x):
            H.remove_edge(a,b);H.add_edges_from(((a,n+j),(b,n+j)))
        if h==2:H.add_edge(n,n+1)
        else:H.add_edges_from((n+3,n+j) for j in range(3))
        yield x,H

started=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"color.cc").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"color.cc"),
                    "-o",str(path/"color.so")],check=True)
    lib=ct.CDLL(str(path/"color.so"));lib.init()
    missed=[]
    def test(G,aut,name,profile):
        n=len(G);ad=[sum(1<<j for j in G[i]) for i in range(n)]
        lib.graph(n,(ct.c_uint64*n)(*ad));out=(ct.c_int*n)()
        colored=lib.parent(out)
        E=list(G.edges())
        if colored:
            cm=list(out)
            assert all(x.bit_count()==3 for x in cm) and all(not(cm[i]&cm[j]) for i,j in E)
        else:
            print("NO PARENT PALETTE",name,flush=True)
        for v in range(n):
            if v!=min(p[v] for p in aut):continue
            ports=sorted(G[v])
            if colored:
                # The three rows containing the deleted vertex miss all ports.
                # Swap two of the other five rows whose port traces are disjoint.
                empty=[i for i in range(8) if cm[v]>>i&1]
                rest=[i for i in range(8) if i not in empty]
                i,j=next((i,j) for i,j in combinations(rest,2)
                         if not any((cm[u]>>i&1) and (cm[u]>>j&1) for u in ports))
                perm={i:j,j:i}
                for s,t in zip(empty,[t for t in rest if t not in perm]):
                    perm[s]=t;perm[t]=s
                assert sorted(perm.values())==list(range(8))
                assert all(not ((cm[u]>>r&1) and (cm[u]>>perm[r]&1))
                           for r in range(8) for u in ports)
            if profile is None:continue
            h=lib.patch(v,100,out)
            if not h:h=lib.patch(v,1800,out)
            if h:
                cm16=list(out);a,b,c=(cm16[u] for u in ports)
                assert cm16[v]==0 and all(m.bit_count()==6 for i,m in enumerate(cm16) if i!=v)
                assert all(not(cm16[i]&cm16[j]) for i,j in E)
                assert ((a&b)|(b&c)|(a&c)).bit_count()==h
                square=any(ad[i]&ad[j]&~(1<<v) for i,j in combinations(ports,2))
                assert h==1+bool(square)
            else:
                missed.append((name,v))
                print("NEEDS EXACT LP",name,v,flush=True)
            profile[h]+=1
        return colored

    G=nx.complete_graph(4)
    _,a,f=canon(G)
    gen=[(G,a,f)]
    parents={}
    for n in range(6,17,2):
        nxt={}
        for G,a,f in gen:
            for _,H in children(G,a,f,2):
                k,b,g=canon(H)
                if k not in nxt:
                    nxt[k]=(H,b,g)
                    if min(map(len,g))>=4 and not any(nx.triangles(H).values()):
                        parents[k]=(H,b,g)
        gen=list(nxt.values())
    roots={}
    for L in (8,12,16):
        G=ring(L);k,a,f=canon(G);roots[L]=G,a,f;parents[k]=G,a,f
    print("base direct double-law parent palettes",
          sum(test(G,a,k.hex(),None) for k,(G,a,f) in parents.items()),"/",len(parents),flush=True)

    for L,(G,a,f) in roots.items():
        first={};second=set();profile=Counter();firstok=secondok=0
        for x,H in children(G,a,f,3):
            k,b,g=canon(H);first.setdefault(k,(x,H,b,g))
        for x,H,b,g in first.values():
            firstok+=test(H,b,(L,x),None)
            for y,J in children(H,b,g,3):
                k,c,_=canon(J)
                if k in second:continue
                second.add(k)
                secondok+=test(J,c,(L,x,y),profile)
        print("L",L,"direct double-law parent palettes: level 1",firstok,"/",len(first),
              "level 2",secondok,"/",len(second),"second exact numerator /16 or 0 if pending",
              sorted(profile.items()),"seconds",round(time.monotonic()-started,1),flush=True)
    print("ALL PENDING",missed,flush=True)
```

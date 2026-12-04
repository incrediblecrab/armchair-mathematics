```python
import ctypes as ct
import os, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
from itertools import combinations
import networkx as nx

# Two exact lower bounds. With X the port count and M=1[X>=2],
# X<=1+2M gives E[M]>=1/16. If ports a,b share another neighbor z,
# 1[a]+1[b]+1[z]<=1+M gives E[M]>=1/8.
# Try to attain the applicable bound with explicit integer path multiplicities:
# a 16-row law assembled from two 8-row lists with possibly unequal port counts.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
using U=uint64_t;
using D=std::array<U,48>;
static U compatible[7][256],all,adj[48],active;
static int masks[56],n,limit,solution[48];
static int pc(U x){return __builtin_popcountll(x);}
static int ix(U x){return __builtin_ctzll(x);}
static U image(U x){
 U a=0;
 for(int k=0;k<7;k++,x>>=8)a|=compatible[k][x&255];
 return a;
}
static bool dfs(D &d,U queue){
 if(--limit<0)return false;
 while(queue){
  int i=ix(queue); queue&=queue-1;
  U allow=image(d[i]);
  for(U nb=adj[i]&active;nb;nb&=nb-1){
   int j=ix(nb); U a=d[j]&allow;
   if(!a)return false;
   if(a!=d[j]){d[j]=a;queue|=U(1)<<j;}
  }
 }
 int best=-1,size=57,pressure=-1;
 for(U a=active;a;a&=a-1){
  int i=ix(a),s=pc(d[i]);
  if(s<=1||s>size)continue;
  int p=0; for(U b=adj[i]&active;b;b&=b-1)p+=56-pc(d[ix(b)]);
  if(s<size||p>pressure){best=i;size=s;pressure=p;}
 }
 if(best<0){
  for(U a=active;a;a&=a-1){int i=ix(a);solution[i]=masks[ix(d[i])];}
  return true;
 }
 // Least constraining value first; a failed node budget is never a certificate.
 std::array<std::pair<int,int>,56> rank;
 int k=0;
 for(U a=d[best];a;a&=a-1){
  int i=ix(a),s=0; U allow=compatible[i/8][1<<(i%8)];
  for(U b=adj[best]&active;b;b&=b-1)s+=pc(allow&d[ix(b)]);
  rank[k++]={-s,i};
 }
 std::sort(rank.begin(),rank.begin()+k);
 for(int j=0;j<k&&limit>0;j++){
  D e=d;e[best]=U(1)<<rank[j].second;
  if(dfs(e,U(1)<<best))return true;
 }
 return false;
}
static bool half(int v,const int *port,const int *colors,int budget,int *out){
 active=(U(1)<<n)-1;
 active&=~(U(1)<<v);
 D d;d.fill(all); U queue=0;
 for(int i=0;i<3;i++){
  int u=port[i];active&=~(U(1)<<u);
  U keep=0;
  for(int j=0;j<56;j++)if(!(masks[j]&colors[i]))keep|=U(1)<<j;
  for(U nb=adj[u];nb;nb&=nb-1){int j=ix(nb);d[j]&=keep;queue|=U(1)<<j;}
 }
 for(U a=active;a;a&=a-1)if(!d[ix(a)])return false;
 limit=budget;
 if(!dfs(d,queue&active))return false;
 for(int i=0;i<n;i++)out[i]=(active>>i&1)?solution[i]:0;
 for(int i=0;i<3;i++)out[port[i]]=colors[i];
 return true;
}
extern "C" void init(){
 int k=0;
 for(int m=0;m<256;m++)if(pc(m)==3)masks[k++]=m;
 all=(U(1)<<56)-1;
 for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(masks[i]&masks[j]))
  compatible[i/8][1<<(i%8)]|=U(1)<<j;
 for(int k=0;k<7;k++)for(int j=1;j<256;j++)
  compatible[k][j]=compatible[k][j&-j]|compatible[k][j&(j-1)];
}
extern "C" void graph(int N,const U *g){n=N;std::copy(g,g+n,adj);}
static void groups(int triple,const int *counts,int *c){
 int k=!!triple;
 for(int i=0;i<3;i++){
  c[i]=(triple>>i)&1;
  for(int h=0;h<counts[i];h++)c[i]|=1<<(k++);
 }
 if(k>8)std::abort();
}
extern "C" int cert(int v,int budget,int *out){
 int p[3],k=0,necessary=0;
 for(U a=adj[v];a;a&=a-1)p[k++]=ix(a);
 if(k!=3)std::abort();
 for(int i=0;i<3;i++)for(int j=0;j<i;j++)
  if((adj[p[i]]&adj[p[j]])&~(U(1)<<v))necessary|=(1<<i)|(1<<j);
 int c[3],a[48],b[48];
 if(necessary){
  int majority[2]={7,necessary};
  for(int m:majority){
   int t[3];for(int i=0;i<3;i++)t[i]=3-((m>>i)&1);
   groups(m,t,c);
   if(half(v,p,c,budget,a)){
    for(int i=0;i<n;i++)out[i]=a[i]|(a[i]<<8);
    return 2;
   }
  }
 }else{
  int patterns[][3]={{3,2,2},{2,3,2},{2,2,3},{1,3,3},{3,1,3},{3,3,1},
                      {4,2,1},{4,1,2},{2,4,1},{1,4,2},{2,1,4},{1,2,4}};
  for(auto &t:patterns){
   groups(7,t,c);
   if(!half(v,p,c,budget,a))continue;
   int u[3]={5-t[0],5-t[1],5-t[2]};groups(0,u,c);
   if(!half(v,p,c,budget,b))continue;
   for(int i=0;i<n;i++)out[i]=a[i]|(b[i]<<8);
   return 1;
  }
 }
 return 0;
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"c.cc").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"c.cc"),
                    "-o",str(path/"c.so")],check=True)
    lib=ct.CDLL(str(path/"c.so"))
    lib.init()
    def ring(L):
        G=nx.Graph()
        for i in range(L):
            G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
        return G
    def canon(G):
        ok,E=nx.check_planarity(G)
        assert ok
        n=len(G); rot=[tuple(E.neighbors_cw_order(i)) for i in range(n)]
        seen=set()
        faces=[E.traverse_face(i,j,seen) for i in range(n) for j in rot[i] if (i,j) not in seen]
        sig=[[] for i in range(n)]
        for f in faces:
            for i in f:sig[i].append(len(f))
        def colors(seq):
            lab={x:i for i,x in enumerate(sorted(set(seq)))}
            return [lab[x] for x in seq]
        col=colors([tuple(sorted(t)) for t in sig])
        while True:
            new=colors([(col[i],tuple(sorted(col[j] for j in rot[i]))) for i in range(n)])
            if new==col:break
            col=new
        counts=Counter(col); rare=min(counts,key=lambda x:(counts[x],x))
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
    def children(G,aut,faces):
        pool=set()
        for f in faces:
            pool.update(tuple(sorted(x)) for x in combinations(
                [edge(f[i-1],f[i]) for i in range(len(f))],3))
        while pool:
            x=min(pool)
            pool.difference_update(tuple(sorted(edge(p[a],p[b]) for a,b in x)) for p in aut)
            n,H=len(G),G.copy()
            for j,(a,b) in enumerate(x):
                H.remove_edge(a,b);H.add_edges_from([(a,n+j),(b,n+j),(n+3,n+j)])
            yield x,H
    total=Counter()
    for L in (8,12,16):
        G=ring(L);_,aut,faces=canon(G)
        first={};second=set();summary=Counter(); unresolved=Counter()
        for x,H in children(G,aut,faces):
            k,a,f=canon(H)
            first.setdefault(k,(x,H,a,f))
        raw=0;cases=0
        for j,(x,H,a,f) in enumerate(first.values()):
            batch=Counter()
            for y,J in children(H,a,f):
                raw+=1
                k,b,_=canon(J)
                if k in second:continue
                second.add(k)
                n=len(J)
                ad=[sum(1<<u for u in J[i]) for i in range(n)]
                lib.graph(n,(ct.c_uint64*n)(*ad))
                out=(ct.c_int*n)()
                edges=list(J.edges())
                for v in range(n):
                    if v!=min(p[v] for p in b):continue
                    cases+=1
                    h=lib.cert(v,90,out)
                    if h:
                        masks=list(out);ports=sorted(J[v])
                        assert not masks[v] and all(m.bit_count()>=6 for i,m in enumerate(masks) if i!=v)
                        assert all(not(masks[a]&masks[b]) for a,b in edges)
                        i1,i2,i3=(masks[t] for t in ports)
                        assert ((i1&i2)|(i2&i3)|(i1&i3)).bit_count()==h
                        sq=any((ad[u]&ad[t])&~(1<<v) for u,t in combinations(ports,2))
                        assert h==1+bool(sq)
                    else:
                        unresolved[j]+=1
                    batch[h]+=1
            summary.update(batch)
            print("L",L,"first child",j,"counts [unresolved,1/16,1/8]",
                  [batch[t] for t in range(3)],"elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>267:
                print("TIME CHECKPOINT",L,j,sorted(summary.items()),flush=True)
                raise SystemExit
        total.update(summary)
        print("SECOND",L,"first distinct",len(first),"second move orbits",raw,
              "second distinct",len(second),"deletion orbits",cases,
              "counts",sorted(summary.items()),"unresolved groups",dict(unresolved),flush=True)
    print("ALL SECOND",sorted(total.items()),flush=True)
```

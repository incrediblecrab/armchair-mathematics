```python
# Each run is fresh. Print graph6 representatives, not checkpoint paths.
import ctypes as ct, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict, deque
import networkx as nx

src = r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
#define EACH(i,m) for(U q_##i=(m);q_##i;q_##i&=q_##i-1) if(int i=__builtin_ctz(q_##i);true)
void exclude(int n,const U*A,unsigned char*ok){
 U full=(1u<<n)-1;
 for(U s=31;s<=full;){
  U l=s&-s,t=s+l,next=t|(((s^t)>>2)/l),rem=s,e[2]={};int c=0;bool good=true;
  while(rem&&good){
   if(c==2){good=false;break;}
   U f=rem&-rem,b=f;int sum=0;
   while(f){
    int i=__builtin_ctz(f);f&=f-1;U a=A[i]&s;int d=pc(a);
    if(d>2){good=false;break;} if(d<=1)e[c]|=1u<<i;
    sum+=d;f|=a&~b;b|=a;
   }
   if(sum!=2*(pc(b)-1))good=false;
   ++c;rem&=~b;
  }
  if(good){
   auto ban=[&](U m){U w=full^s;for(U z=w;;z=(z-1)&w){ok[m|z]=0;if(!z)break;}};
   EACH(i,e[0]){if(c==1)ban(1u<<i);else {EACH(j,e[1])ban((1u<<i)|(1u<<j));}}
  }
  s=next;
 }
}
bool gw(int n,const U*A){
 U all=(1u<<n)-1;
 for(int u=0;u<n;++u){
  U s=all&~(A[u]|(1u<<u));
  for(;;){
   bool change=false,edge=false;
   EACH(i,s){
    U a=A[i]&s;edge|=bool(a);
    EACH(j,a)if(!(a&~(A[j]|(1u<<j)))){s^=1u<<i;change=true;break;}
    if(change)break;
   }
   if(!edge)return true;if(!change)break;
  }
 }
 return false;
}
extern "C" U game(int n,const U*A,int h,int x,int y){
 U all=(1u<<h)-1,N[26],W[26][26],P[26][26],Q[26][26],L[4][256]={};
 for(int i=0;i<n;++i)N[i]=A[i]|(1u<<i);
 for(int b=0;b<(h+7)/8;++b)for(int s=1;s<256;++s){
  int i=8*b+__builtin_ctz(s);
  L[b][s]=L[b][s&(s-1)]|(i<h?(N[i]&all):0);
 }
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)W[i][j]=all&~(N[i]|N[j]);
 while(W[x][y]){
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   U s=W[i][j];P[i][j]=L[0][s&255]|L[1][s>>8&255]|L[2][s>>16&255]|L[3][s>>24];
  }
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   U t=all;EACH(a,N[i]){t&=P[a][j];if(!t)break;} Q[i][j]=t;
  }
  bool change=false;
  for(int i=0;i<n;++i)for(int j=i;j<n;++j){
   U t=W[i][j];EACH(b,N[j]){t&=Q[i][b];if(!t)break;}
   change|=t!=W[i][j];W[i][j]=W[j][i]=t;
  }
  if(!change)break;
 }
 return W[x][y];
}
extern "C" int grow(int n,const U*A,int ff,U*out){
 U all=(1u<<n)-1,in=0,off=0,B[26];int k=0;
 if(ff){
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j&&!(A[i]&~(A[j]|(1u<<j)))){
   in|=1u<<i;off|=1u<<j;
  }
  if(in&off)return 0;
 }
 std::vector<unsigned char> ok(all+1,1);exclude(n,A,ok.data());
 U free=all&~(in|off);
 for(U s=free;;s=(s-1)&free){
  U m=s|in;
  if(m&&ok[m]&&pc(m)<=n-4){
   bool pass=true;
   for(int i=0;i<n;++i){
    if(ff&&(!(A[i]&~m)||!(m&~(A[i]|(1u<<i))))){pass=false;break;}
    B[i]=A[i]|(((m>>i)&1)<<n);
   }
   B[n]=m;if(pass&&!gw(n+1,B)&&game(n+1,B,n+1,0,0))out[k++]=m;
  }
  if(!s)break;
 }
 return k;
}
'''
tmp = tempfile.TemporaryDirectory()
p = Path(tmp.name)
(p/"a.cc").write_text(src)
subprocess.run(["g++","-shared","-fPIC","-std=c++17","-O3",str(p/"a.cc"),"-o",str(p/"a.so")],check=True)
lib=ct.CDLL(str(p/"a.so"))
U=ct.c_uint32
def ar(A): return (U*len(A))(*A)
def adj(G): return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
def g6(A):
    G=nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in range(i) if a>>j&1)
    return nx.to_graph6_bytes(G,header=False).strip().decode()
def inv(A):
    deg=tuple(map(int.bit_count,A))
    return tuple(sorted((deg[i],tuple(sorted((deg[j],(A[j]&a).bit_count()) for j in range(len(A)) if a>>j&1))) for i,a in enumerate(A)))
class Iso:
    def __init__(self): self.b=defaultdict(list);self.items=[]
    def add(self,A):
        b=self.b[inv(A)]
        if any(A==F for F,_ in b):return False
        G=nx.from_graph6_bytes(g6(A).encode())
        if any(nx.is_isomorphic(G,H) for _,H in b): return False
        b.append((A,G));self.items.append(A);return True
def extensions(A,ff):
    n=len(A);out=(U*(1<<n))()
    for m in out[:lib.grow(n,ar(A),ff,out)]:
        yield tuple(a|((m>>i&1)<<n) for i,a in enumerate(A))+(m,)
def delete(A,v):
    lo=(1<<v)-1
    return tuple((a&lo)|((a>>1)&~lo) for i,a in enumerate(A) if i!=v)
def conn(A):
    m=1
    while True:
        t=m
        for i,a in enumerate(A):
            if m>>i&1:t|=a
        if t==m:return t==(1<<len(A))-1
        m=t
def ff(A):
    return not any(i!=j and not(a&~(b|1<<j)) for i,a in enumerate(A) for j,b in enumerate(A))
prev=[adj(nx.petersen_graph())]
start=time.monotonic()
for n in (11,12,13,14):
    fam,parents=Iso(),Iso()
    def process(A,onlyff=False):
        for F in extensions(A,onlyff):fam.add(F)
    for A in prev:
        parents.add(A)
        process(A)
    cursor=0
    while cursor<len(fam.items):
        A=fam.items[cursor];cursor+=1
        for v in range(n):
            B=delete(A,v)
            if conn(B) and parents.add(B):process(B,onlyff=(n==14))
        if time.monotonic()-start>235:break
    prev=fam.items
    core=[A for A in prev if ff(A)]
    print("order",n,"distinct reached",len(prev),"fold-free",len(core),
          "processed",cursor,"parents",len(parents.items),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if n==14:
        print("graph6",repr([g6(A) for A in core]),flush=True)
```


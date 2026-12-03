```python
import base64, itertools as it, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:return [s.decode() for n in range(4,15,2) for s in
                   subprocess.check_output([exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    out=[];prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1;buckets,cur,labels=defaultdict(list),[],set()
        def add(es):
            es=tuple(sorted((min(a,b),max(a,b)) for a,b in es))
            if es in labels:return
            labels.add(es);cnt=Counter(es);h=nx.Graph();h.add_nodes_from(range(n))
            h.add_edges_from((a,b,{"m":m}) for (a,b),m in cnt.items())
            pre={}
            for v,ds in nx.all_pairs_shortest_path_length(h):
                shells=Counter(ds.values())
                pre[v]=(tuple(shells[i] for i in range(len(shells))),
                        tuple(sorted((u==v,e["m"]) for u,e in h[v].items())))
            tag={v:hash((pre[v],tuple(sorted((e["m"],pre[u]) for u,e in h[v].items())))) for v in h}
            nx.set_node_attributes(h,tag,"t")
            key=tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buckets[key]):return
            buckets[key].append(h);cur.append(es)
            if len(cnt)==len(es) and all(a!=b for a,b in es):out.append(g6(h))
        for es in prev:
            if n<14:
                for a,b in set(es):
                    rest=list(es);rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in es) or len(es)-len(set(es))>2:continue
            seen=set()
            for i,j in it.combinations(range(len(es)),2):
                k=es[i],es[j]
                if k in seen:continue
                seen.add(k);rest=[e for q,e in enumerate(es) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=k;add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return out
codes=bases()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
h=nx.cycle_graph(16)
h.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes.append(g6(h))
for s in """13524 02345 01345 01425 01235 01234
12534 02345 04135 02415 01235 01234
12354 03425 01354 01245 01253 01234
13254 02435 01543 01524 01253 01234
13524 02345 01435 02415 01253 01234
13254 03425 01345 02514 01253 01234
13425 02354 01543 01452 01325 01234""".splitlines():
    rows=s.split();h=nx.Graph();h.add_nodes_from(range(30))
    for v,row in enumerate(rows):
        for i,w in enumerate(map(int,row)):
            h.add_edge(5*v+i,5*v+(i+1)%5)
            h.add_edge(5*v+i,5*w+rows[w].index(str(v)))
    codes.append(g6(h))
meta=[];lines=[]
for code in codes:
    h=nx.from_graph6_bytes(code.encode());cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in it.combinations(ps,2)):continue
        rem=sorted(set(h)-{v});ix={u:i for i,u in enumerate(rem)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in rem]
        odd=[] if len(h)!=30 else [sum(1<<ix[u] for u in range(k,k+5))
                                   for k in range(0,30,5) if v not in range(k,k+5)]
        meta.append((code,v))
        lines.append(" ".join(map(str,[len(rem),*(ix[u] for u in ps),*adj,len(odd),*odd])))
assert len(meta)==5638
src=r"""
#include <cstdint>
#include <cstdio>
#include <cstring>
using M=uint32_t;
int n,p[3],nc; M full,nb[32],n2[32],n3[32],cy[8],ports;
unsigned char tab[615];
M lo(M x){return x&-x;}
int ix(M x){return __builtin_ctz(x);}
M nxt(M s){M out=0;while(s){M v=lo(s);s-=v;out|=nb[ix(v)];}return out;}
void color(M A,M B){
  for(int j=0;j<nc;j++)if(!(cy[j]&(A|B)))return;
  M U=full&~(A|B),un=U,ones=0,f[3];int nf=0,a[3],b[3];
  while(un){
    M x=lo(un),cc=0;bool odd=false;
    while(x){M y=nxt(x);if(x&y)return;if(odd)ones|=x;cc|=x;x=y&U&~cc;odd=!odd;}
    un&=~cc;if(cc&ports)f[nf++]=cc&ports;
  }
  for(int j=0;j<3;j++){
    int u=p[j];M x=1u<<u;
    a[j]=(A&x)?0:(A&nb[u])?1:2;b[j]=(B&x)?0:(B&nb[u])?1:(B&n2[u])?2:3;
  }
  for(int m=0;m<(1<<nf);m++){
    M z=ones;for(int j=0;j<nf;j++)if(m&(1<<j))z^=f[j];int t=0;
    for(int j=0;j<3;j++)t=17*t+(!a[j]?11+b[j]:!b[j]?14+a[j]:
                       6*int((z>>p[j])&1u)+3*(a[j]-1)+b[j]-1);
    tab[t/8]|=1u<<(t%8);
  }
}
void as(M A,M av,M B){color(A,B);while(av){M v=lo(av);av-=v;as(A|v,av&~n2[ix(v)],B);}}
void bs(M B,M av){as(0,full&~B,B);while(av){M v=lo(av);av-=v;bs(B|v,av&~n3[ix(v)]);}}
int main(){
 while(scanf("%d%d%d%d",&n,p,p+1,p+2)==4){
  full=(1u<<n)-1;ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
  for(int i=0;i<n;i++)if(scanf("%u",nb+i)!=1)return 1;
  if(scanf("%d",&nc)!=1)return 1;for(int i=0;i<nc;i++)if(scanf("%u",cy+i)!=1)return 1;
  for(int i=0;i<n;i++){n2[i]=nb[i]|nxt(nb[i])|(1u<<i);n3[i]=n2[i]|nxt(n2[i]);}
  memset(tab,0,sizeof(tab));bs(0,full);fwrite(tab,1,sizeof(tab),stdout);
 }
}
"""
# A,B,C are the three exposed-side lobe types. For a group of B and a
# group of C use their common transitions. Compute *all* transitions of
# A that would close a compatible triangle presenting a tuple in W.
# Remove precisely the A's hitting that witness set, then refine B or C.
search=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using M=uint32_t;
using Cube=array<M,289>;
using I=long long;
constexpr M FULL=(1u<<17)-1;
vector<Cube> T;
vector<array<int,3>> W;
struct Node {Cube t;int l=-1,r=-1,n,leaf=-1;};
vector<Node> tree;
int N;
int make(const vector<int>& g){
 int ni=tree.size();tree.emplace_back();Node v{};v.n=g.size();
 v.t=T[g.front()];for(int h:g)for(int j=0;j<289;j++)v.t[j]&=T[h][j];
 if(g.size()==1)v.leaf=g[0];
 else{
   int at=-1,bit=-1,best=1000000;
   // Isolate small exceptional subfamilies without producing a long chain.
   int goal=max(1,int(g.size()/8));
   for(int j=0;j<289;j++){
     M may=0;for(int h:g)may|=T[h][j];
     M diff=may&~v.t[j];
     while(diff){
       M b=diff&-diff;diff-=b;int count=0;
       for(int h:g)count+=bool(T[h][j]&b);
       int d=abs(min(count,int(g.size())-count)-goal);
       if(d<best){best=d;at=j;bit=b;}
       if(!best)break;
     }
     if(!best)break;
   }
   assert(at>=0);
   vector<int>a,b;for(int h:g)((T[h][at]&bit)?a:b).push_back(h);
   if(a.size()<b.size())a.swap(b);
   v.l=make(a);v.r=make(b);
 }
 tree[ni]=v;return ni;
}
I boxes=0,covered=0,miss=0,lost=0,worst=0,leafpairs=0;
vector<array<int,3>> examples;
auto deadline=chrono::steady_clock::now();
void run(int ib,int ic,const vector<int>& candidates){
 const Node &b=tree[ib],&c=tree[ic];
 I weight=I(b.n)*c.n;
 if((boxes&255)==0 && chrono::steady_clock::now()>deadline){
    lost+=weight*candidates.size();return;
 }
 boxes++;
 Cube need{};
 for(auto w:W){
   int aa=w[0]*17,bb=w[1]*17,cc=w[2]*17;
   for(int j=0;j<17;j++){
     M x=b.t[bb+j],ys=0;
     while(x){int k=__builtin_ctz(x);x&=x-1;ys|=c.t[cc+k];}
     while(ys){int i=__builtin_ctz(ys);ys&=ys-1;need[aa+i]|=1u<<j;}
   }
 }
 vector<int> rest;
 vector<int> nz;for(int j=0;j<289;j++)if(need[j])nz.push_back(j);
 for(int h:candidates){
   bool ok=false;
   for(int j:nz)if(T[h][j]&need[j]){ok=true;break;}
   if(!ok)rest.push_back(h);
 }
 covered+=weight*(candidates.size()-rest.size());
 if(ib==0&&ic==0)printf("root: %d of %d first types certify both other lobes unspecified\n",N-int(rest.size()),N);
 if(rest.empty())return;
 if(b.n==1&&c.n==1){
   miss+=rest.size();leafpairs++;
   worst=max(worst,I(rest.size()));
   for(int h:rest)if(examples.size()<8)examples.push_back({h,b.leaf,c.leaf});
   return;
 }
 if(b.n>=c.n){run(b.l,ic,rest);run(b.r,ic,rest);}
 else {run(ib,c.l,rest);run(ib,c.r,rest);}
}
int main(){
 int m;if(fread(&N,4,1,stdin)!=1||fread(&m,4,1,stdin)!=1)return 1;
 W.resize(m);T.resize(N);
 if(fread(W.data(),sizeof(W[0]),m,stdin)!=unsigned(m)||
    fread(T.data(),sizeof(Cube),N,stdin)!=unsigned(N))return 1;
 vector<int> all(N);iota(all.begin(),all.end(),0);
 tree.reserve(2*N);make(all);
 deadline=chrono::steady_clock::now()+chrono::seconds(155);
 run(0,0,all);
 assert(covered+miss+lost==I(N)*N*N);
 printf("front triangle: certified %lld, no universal exposed tuple %lld, budget-unresolved %lld, boxes %lld, exceptional leaf pairs %lld, worst %lld\n",
        covered,miss,lost,boxes,leafpairs,worst);
 for(auto t:examples)printf("MISS %d %d %d\n",t[0],t[1],t[2]);
 if(!lost&&!miss)puts("FULL PRISM COVER");
}
"""
Wdata="c-pOzAr8Vo5JiVTa40069svg@ARGeArWb%vi$GN(xB@k`EfT>A5UprxX~58A!)Im}0-{YS7&&==|DV6%^qJ@=Sly6gt9*>$E_XUA*KLZ!Bl^T6M7h2*amG%F&!S5)SRzafk)uZ*9Js<9tjpE7EcTYjSTZ0AIfpPs)f;BPIatzSCaodFMNcF;k*9uK<`?6V3`N2@RDq5#m2b$R#W^yL&Qn8(ONx_3C$f#bZ?P_qu`S5tXj;&tnlJ@nW(#UE@^d~M?sTswfs$J`oWsG)RJ<|_{9l*sYb!(n`s=&^h~-1%"
W=np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(Wdata)),np.uint8),
                count=4913,bitorder="little").reshape(17,17,17)
assert W.sum()==2596
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],np.uint8)
small=[]
for t in sorted(map(tuple,np.argwhere(W)),key=lambda t:sum(int(E[i].sum()) for i in t)):
    if not any(all(D[i,j] for i,j in zip(s,t)) for s in small):small.append(t)
check=np.zeros_like(W)
for a,b,c in small:check|=D[a,:,None,None]&D[b,None,:,None]&D[c,None,None,:]
assert np.array_equal(check,W)
print("minimal sufficient exposed patterns",len(small),flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("t",src),("search",search)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True).stdout
    assert len(raw)==615*len(meta)
    X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    # T[a,i,j] allows a matching profile stronger than a, an incoming
    # cycle profile stronger than i, and an outgoing profile accepting j.
    # Elementwise containment of such tensors preserves every witness.
    uniq={}
    for st in range(0,len(X),96):
        for p in it.permutations(range(3)):
            y=X[st:st+96].transpose((0,)+tuple(1+j for j in p))
            y=(y@E>0).astype(np.uint8)
            y=((D@y)>0).astype(np.uint8)
            # axis 1 is matching, axis 2 incoming, axis 3 outgoing
            y=np.stack([y[:,D[a].astype(bool)].max(axis=1) for a in range(17)],axis=1)
            rows=np.packbits(y.reshape(len(y),4913),axis=1,bitorder="little")
            for j,row in enumerate(rows):uniq.setdefault(int.from_bytes(row.tobytes(),"little"),(*meta[st+j],p))
    mins=[]
    for t in sorted(uniq,key=lambda t:(t.bit_count(),t)):
        if not any((t&u)==u for u in mins):mins.append(t)
    print("distinct oriented tensors",len(uniq),"inclusion-minimal",len(mins),
          "setup seconds",round(time.monotonic()-start,1),flush=True)
    mats=np.array([[(t>>(17*i))&131071 for i in range(289)] for t in mins],dtype="<u4")
    inp=np.array([len(mins),len(small)],dtype="<i4").tobytes()+np.array(small,dtype="<i4").tobytes()+mats.tobytes()
    res=subprocess.run([str(path/"search")],input=inp,stdout=subprocess.PIPE,check=True,timeout=195)
    print(res.stdout.decode(),end="")
    for line in res.stdout.decode().splitlines():
        if line.startswith("MISS "):
            print("one-sided miss (base,root,axes matching/in/out):",
                  [uniq[mins[int(i)]] for i in line.split()[1:]])
    if b"FULL PRISM COVER" in res.stdout:
        print("prism: all",17624**6,"ordered exact-table choices,",
              (len(meta)*6)**6,"root/port-bijection choices")
print("seconds",round(time.monotonic()-start,1))
```

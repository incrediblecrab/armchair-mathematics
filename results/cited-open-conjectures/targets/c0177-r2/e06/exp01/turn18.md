```python
import itertools as it
import shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

# Can emitters and receivers occur on the SAME cycle? Test two protocols:
# free emitter bits (process whole cycles in order) and preassigned bits
# (which, if successful, would also permit matching chords of a cycle).
start=time.monotonic()
def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:return [s.decode() for n in range(4,15,2) for s in subprocess.check_output(
        [exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    ans=[];prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1;buck=defaultdict(list);cur=[];labels=set()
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
            k=tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buck[k]):return
            buck[k].append(h);cur.append(es)
            if len(cnt)==len(es) and all(a!=b for a,b in es):ans.append(g6(h))
        for es in prev:
            if n<14:
                for a,b in set(es):
                    rest=list(es);rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in es) or len(es)-len(set(es))>2:continue
            for i,j in it.combinations(range(len(es)),2):
                rest=[e for q,e in enumerate(es) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=es[i],es[j];add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return ans
codes=bases()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
h=nx.cycle_graph(16);h.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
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
            h.add_edge(5*v+i,5*v+(i+1)%5);h.add_edge(5*v+i,5*w+rows[w].index(str(v)))
    codes.append(g6(h))
lines=[];rootcount=0
for s in codes:
    h=nx.from_graph6_bytes(s.encode());cuts=set(nx.articulation_points(h))
    us={u for u in h if u not in cuts and not any(h.has_edge(a,b) for a,b in it.combinations(h[u],2))}
    rootcount+=len(us)
    if not us:continue
    orbit={u:{u} for u in us}
    for f in GraphMatcher(h,h).isomorphisms_iter():
        for u in us:orbit[u].add(f[u])
    for u in sorted(us):
        if u!=min(orbit[u]):continue
        vs=sorted(set(h)-{u});ix={v:i for i,v in enumerate(vs)}
        adj=[sum(1<<ix[w] for w in h[v] if w!=u) for v in vs]
        lines.append(" ".join(map(str,[len(vs),*(ix[v] for v in sorted(h[u])),*adj])))
assert (rootcount,len(lines))==(5638,3436)
dfs=r"""
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
using M=uint32_t;
int n,p[3];M adj[32],ball[4][32],col[4];unsigned char tab[615];
M expand(M x){M y=x;while(x){int i=__builtin_ctz(x);x&=x-1;y|=adj[i];}return y;}
void rec(M av,std::array<M,4> ban){
 if(!av){
  int k=0,rev=0;
  for(int u:p){M b=1u<<u;
   int a=(col[2]&b)?0:(col[2]&adj[u])?1:2;
   int d=(col[3]&b)?0:(col[3]&adj[u])?1:(col[3]&ball[2][u])?2:3;
   int t=!a?11+d:!d?14+a:6*int(bool(col[1]&b))+3*(a-1)+d-1;
   k=17*k+t;rev=17*rev+(t<6?t+6:t<12?t-6:t);}
  tab[k/8]|=1u<<(k%8);tab[rev/8]|=1u<<(rev%8);return;
 }
 M one=0,two=0,three=0,four=0;
 for(M d:ban){M ok=av&~d;four|=three&ok;three|=two&ok;two|=one&ok;one|=ok;}
 if(one!=av)return;
 M x=av&~two;if(!x)x=av&~three;if(!x)x=av&~four;if(!x)x=av;
 int u=__builtin_ctz(x);M b=1u<<u;
 for(int c=0;c<4;c++){
  if((ban[c]&b)||(c==1&&!col[0]&&!col[1]))continue;
  auto nb=ban;nb[c]|=ball[c][u];col[c]|=b;rec(av^b,nb);col[c]^=b;}
}
int main(){while(scanf("%d%d%d%d",&n,p,p+1,p+2)==4){
 for(int i=0;i<n;i++)if(scanf("%u",adj+i)!=1)return 1;
 for(int i=0;i<n;i++){ball[0][i]=ball[1][i]=expand(1u<<i);
  ball[2][i]=expand(ball[1][i]);ball[3][i]=expand(ball[2][i]);}
 memset(tab,0,sizeof(tab));rec((1u<<n)-1,{});fwrite(tab,1,sizeof(tab),stdout);
}}
"""
closure=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
using M=uint32_t;using R=array<M,17>;using F=vector<R>;
int wt(const R&r){int t=0;for(auto x:r)t+=__builtin_popcount(x);return t;}
int diag(const R&r){int t=0;for(int i=0;i<17;i++)t+=r[i]>>i&1;return t;}
bool sub(const R&a,const R&b){for(int i=0;i<17;i++)if(a[i]&~b[i])return false;return true;}
bool covers(const F&f,const R&r){for(auto&a:f)if(sub(a,r))return true;return false;}
F reduce(const set<R>&s){
 vector<pair<int,const R*>> order;for(auto&r:s)order.emplace_back(wt(r),&r);
 sort(order.begin(),order.end(),[](auto&a,auto&b){return a.first<b.first;});
 F out;for(auto z:order)if(!covers(out,*z.second))out.push_back(*z.second);return out;
}
struct Look{
 M t[3][64]={};
 Look(const R&b){for(int g=0;g<3;g++)for(int x=1;x<(g==2?32:64);x++)
  t[g][x]=t[g][x&(x-1)]|b[6*g+__builtin_ctz(x)];}
 R prod(const R&a) const{R r;for(int i=0;i<17;i++){M x=a[i];r[i]=t[0][x&63]|t[1][x>>6&63]|t[2][x>>12];}return r;}
};
void stats(int l,const F&f){int d=18;for(auto&r:f)d=min(d,diag(r));
 printf("length %d: minimal %zu least diagonal %d\n",l,f.size(),d);fflush(stdout);}
int main(){
 int n;if(fread(&n,4,1,stdin)!=1)return 1;F g(n);
 if(fread(g.data(),sizeof(R),n,stdin)!=unsigned(n))return 1;
 vector<Look>L;for(auto&r:g)L.emplace_back(r);
 F cur=g;int lower=0;
 for(int l=2;l<=5;l++){
   set<R> s;for(auto&f:L)for(auto&r:cur)s.insert(f.prod(r));
   cur=reduce(s);stats(l,cur);
   if(all_of(cur.begin(),cur.end(),[](auto&r){return diag(r)>0;})){lower=l;break;}
 }
 if(!lower){puts("No universal closed-product bound starting at any tested length.");return 0;}
 for(int pass=0;pass<12;pass++){
   set<R> extra;
   for(auto&f:L)for(auto&r:cur){auto x=f.prod(r);
    if(!diag(x)){printf("Actual extension with zero diagonal at closure pass %d\n",pass+1);return 0;}
    if(!covers(cur,x))extra.insert(x);}
   if(extra.empty()){int d=18;for(auto&r:cur)d=min(d,diag(r));
    printf("FIXED POINT length >=%d, %zu matrices, min diagonal %d, %zu right extensions\n",
       lower,cur.size(),d,cur.size()*g.size());return 0;}
   extra.insert(cur.begin(),cur.end());cur=reduce(extra);
   printf("closure pass %d size %zu\n",pass+1,cur.size());fflush(stdout);
 }
 puts("Closure not exhausted.");
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("dfs",dfs),("closure",closure)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
    raw=subprocess.run([str(path/"dfs")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True,timeout=100).stdout
    assert len(raw)==615*len(lines)
    X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    key=set()
    for p in it.permutations(range(3)):
        z=X.transpose((0,)+tuple(1+j for j in p))
        key.update(map(bytes,np.packbits(z.reshape(len(z),-1),axis=1,bitorder="little")))
    assert len(key)==17624
    X=np.unpackbits(np.frombuffer(b"".join(sorted(key)),np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    R=(1,1,2,3)
    P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
       for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
    E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
    D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],np.uint8)
    def matrices(sel):
        y=X[:,:,:,sel.astype(bool)].max(axis=3)
        f=((D@y>0).astype(np.uint8)@E)>0
        return {int.from_bytes(b.tobytes(),"little") for b in
                np.packbits(f.reshape(len(y),289),axis=1,bitorder="little")}
    free=matrices(D[1]|D[7]);fixed=matrices(D[1]);receive0=matrices(E[1]);receive1=matrices(E[7])
    for name,f in [("mixed roles; free emitter and independently specified receiver bits",
                    free|receive0|receive1),
                   ("mixed roles; every emitter fixed to 0 and every receiver to 1",
                    fixed|receive0)]:
        mn=[]
        for t in sorted(f,key=lambda z:(z.bit_count(),z)):
            if not any((t&u)==u for u in mn):mn.append(t)
        print(name,"distinct",len(f),"minimal",len(mn),flush=True)
        data=np.array([[(t>>(17*i))&131071 for i in range(17)] for t in mn],dtype="<u4")
        try:
            res=subprocess.run([str(path/"closure")],input=len(mn).to_bytes(4,"little")+data.tobytes(),
                               stdout=subprocess.PIPE,check=True,timeout=85)
            print(res.stdout.decode(),end="",flush=True)
        except subprocess.TimeoutExpired as e:
            print((e.stdout or b"").decode(),"closure budget; not exhausted",flush=True)
print("elapsed",round(time.monotonic()-start,1))
```

```python
import itertools as it
import shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

# Remove one limitation of the cycle protocol: allow a matching edge
# whose two ends lie on the SAME cycle. Its ordinary bit is chosen
# jointly, not guessed independently at its two ends.
start=time.monotonic()
def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:return [s.decode() for n in range(4,15,2) for s in subprocess.check_output(
        [exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    result=[];prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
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
            if len(cnt)==len(es) and all(a!=b for a,b in es):result.append(g6(h))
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
    return result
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
lines=[]
for code in codes:
    h=nx.from_graph6_bytes(code.encode());cuts=set(nx.articulation_points(h))
    us={u for u in h if u not in cuts and not any(h.has_edge(a,b) for a,b in it.combinations(h[u],2))}
    if not us:continue
    orbit={u:{u} for u in us}
    for f in GraphMatcher(h,h).isomorphisms_iter():
        for u in us:orbit[u].add(f[u])
    for u in us:
        if u!=min(orbit[u]):continue
        vs=sorted(set(h)-{u});ix={v:i for i,v in enumerate(vs)}
        adj=[sum(1<<ix[w] for w in h[v] if w!=u) for v in vs]
        lines.append(" ".join(map(str,[len(vs),*(ix[v] for v in sorted(h[u])),*adj])))
assert len(lines)==3436
dfs=r"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <array>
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
 memset(tab,0,sizeof(tab));rec((1u<<n)-1,{});fwrite(tab,1,sizeof(tab),stdout);}}
"""
chord=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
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
R flip(const R&r){R t;for(int i=0;i<17;i++){M x=r[i];int j=i<6?i+6:i<12?i-6:i;
 t[j]=((x&63)<<6)|((x>>6)&63)|(x&~4095u);}return t;}
R transpose(const R&r){R t{};for(int i=0;i<17;i++){M x=r[i];while(x){int j=__builtin_ctz(x);x&=x-1;t[j]|=1u<<i;}}return t;}
F readf(){int n;if(fread(&n,4,1,stdin)!=1)abort();F f(n);
 if(fread(f.data(),sizeof(R),n,stdin)!=unsigned(n))abort();return f;}
struct Node{int n=0,left=-1,right=-1;R a,b,at,bt;};
vector<Node> T;
int tree(const F&f,vector<int> g){
 int ni=T.size();T.emplace_back();Node v;v.n=g.size();v.a=f[g[0]];
 for(int h:g)for(int j=0;j<17;j++)v.a[j]&=f[h][j];
 v.b=flip(v.a);v.at=transpose(v.a);v.bt=transpose(v.b);
 if(v.n>1){int best=-1,at=-1;M bit=0;
   for(int j=0;j<17;j++){int count[17]={};for(int h:g){
     M d=f[h][j]&~v.a[j];while(d){count[__builtin_ctz(d)]++;d&=d-1;}}
     for(int k=0;k<17;k++)if(count[k]&&count[k]<v.n){
       int score=v.n-abs(min(v.n-count[k],count[k])-max(1,v.n/5));
       if(score>best){best=score;at=j;bit=1u<<k;}}}
   assert(best>=0);vector<int>a,b;for(int h:g)((f[h][at]&bit)?a:b).push_back(h);
   if(a.size()>b.size())a.swap(b);v.left=tree(f,a);v.right=tree(f,b);
 }
 T[ni]=v;return ni;
}
int root(const F&f){vector<int>g(f.size());iota(g.begin(),g.end(),0);return tree(f,g);}
bool closed(const R&e,const R&a,const R&r,const R&bt){
 for(int i=0;i<17;i++)if(bt[i]){
  M j=e[i],k=0;while(j){k|=a[__builtin_ctz(j)];j&=j-1;}
  while(k){if(r[__builtin_ctz(k)]&bt[i])return true;k&=k-1;}
 }return false;
}
long long visits=0,covered=0;int misses=0;
chrono::steady_clock::time_point deadline;
int run(array<int,4> q){
 visits++;
 if((visits&16383)==0&&chrono::steady_clock::now()>deadline)return -1;
 auto&e=T[q[0]];auto&a=T[q[1]];auto&r=T[q[2]];auto&b=T[q[3]];
 if(closed(e.a,a.a,r.a,b.at)||closed(e.b,a.a,r.b,b.at)){
  covered+=(long long)e.n*a.n*r.n*b.n;return 1;}
 int j=0;for(int i=1;i<4;i++)if(T[q[i]].n>T[q[j]].n)j=i;
 if(T[q[j]].n==1){misses++;return 0;}
 auto&v=T[q[j]];q[j]=v.left;int s=run(q);if(s!=1)return s;
 q[j]=v.right;return run(q);
}
int main(){
 F g=readf(),e=readf(),r=readf();vector<Look>L;for(auto&m:g)L.emplace_back(m);
 set<R> s;for(auto&f:L)for(auto&m:g)s.insert(f.prod(m));
 F two=reduce(s);s.clear();F cur=two;
 for(;;){set<R>extra;for(auto&f:L)for(auto&m:cur){auto x=f.prod(m);if(!covers(cur,x))extra.insert(x);}
  if(extra.empty())break;extra.insert(cur.begin(),cur.end());cur=reduce(extra);}
 assert(cur.size()==383);
 s.insert(cur.begin(),cur.end());s.insert(g.begin(),g.end());F any=reduce(s);
 printf("arc antichains, length >=1: %zu; length >=2: %zu\n",any.size(),cur.size());
 int least=18;long long bad=0;
 for(auto&m:e){Look look(m);for(auto&a:cur){int d=diag(look.prod(a));least=min(least,d);bad+=!d;}}
 printf("one emitter pinned to a prescribed bit, other >=2 vertices regular: %lld empty diagonals / %zu, least %d\n",
        bad,e.size()*cur.size(),least);fflush(stdout);
 int re=root(e),rr=root(r),h=root(any),c=root(cur);
 for(auto z:{array<int,2>{h,h},array<int,2>{h,c},array<int,2>{c,c}}){
  visits=covered=misses=0;deadline=chrono::steady_clock::now()+chrono::seconds(46);
  int w=run({re,z[0],rr,z[1]});long long total=(long long)e.size()*r.size()*T[z[0]].n*T[z[1]].n;
  printf("minimum arc lengths (%d,%d), universal closed chord %d, visited %lld, certified %lld / %lld%s\n",
         z[0]==h?1:2,z[1]==h?1:2,w,visits,covered,total,
         w<0?" [budget]":!w?" [restricted protocol miss]":"");
  fflush(stdout);if(w==1){assert(covered==total);break;}
 }
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("dfs",dfs),("chord",chord)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
    raw=subprocess.run([str(path/"dfs")],input=("\n".join(lines)+"\n").encode(),stdout=subprocess.PIPE,check=True).stdout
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
    fixed=matrices(D[1]);r0=matrices(E[1])
    g=matrices(D[1]|D[7])|r0|matrices(E[7])
    chunks=[]
    for f in (g,fixed,r0):
        mn=[]
        for t in sorted(f,key=lambda z:(z.bit_count(),z)):
            if not any((t&u)==u for u in mn):mn.append(t)
        rr=np.array([[(t>>(17*i))&131071 for i in range(17)] for t in mn],dtype="<u4")
        chunks.append(len(rr).to_bytes(4,"little")+rr.tobytes())
        print("generator family size",len(f),"minimal",len(rr),flush=True)
    res=subprocess.run([str(path/"chord")],input=b"".join(chunks),stdout=subprocess.PIPE,check=True,timeout=185)
    print(res.stdout.decode(),end="")
print("elapsed",round(time.monotonic()-start,1))
```

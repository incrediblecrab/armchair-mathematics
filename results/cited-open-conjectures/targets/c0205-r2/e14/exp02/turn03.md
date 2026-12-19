```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, networkx as nx

def forest_reps():
    comp = {}
    for n in range(1,13):
        comp[n] = {}
        for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            if max(dict(g.degree()).values()) > 4: continue
            c = nx.bipartite.color(g)
            for k in (0,1):
                X = [v for v in g if c[v] == k]
                Y = [v for v in g if c[v] != k]
                if max(len(X),len(Y)) > 6: continue
                def key(v,p,rev):
                    return str(int((v in X)^rev))+"("+''.join(sorted(
                        key(t,v,rev) for t in g[v] if t != p))+")"
                a,b = (min(key(v,None,r) for v in g) for r in (False,True))
                comp[n][a] = b,len(X),[sum(1<<j for j,x in enumerate(X) if x in g[y]) for y in Y]
    for h in (10,11):
        seen = set()
        for sizes in ([(12,)] if h==11 else [(s,12-s) for s in range(1,7)]):
            for parts in product(*(comp[s].items() for s in sizes)):
                if sum(t[1] for _,t in parts)!=6 or sum(len(t[2]) for _,t in parts)!=6: continue
                key = min(tuple(sorted(a for a,t in parts)),tuple(sorted(t[0] for a,t in parts)))
                if key in seen: continue
                seen.add(key)
                H=[]; off=0
                for _,(_,n,rows) in parts:
                    H.extend(m<<off for m in rows); off+=n
                union=[0]*64
                for s in range(1,64):
                    union[s]=union[s&(s-1)]|H[(s&-s).bit_length()-1]
                if any(s.bit_count()>v.bit_count() for s,v in enumerate(union)):
                    yield (h,*H)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
using A=array<int,6>;
int c[64],lo[64];
A tr(A a){A t{};for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(a[i]>>j&1)t[j]|=1<<i;return t;}
struct O{int i,j,w,u;};
struct E{int y,x;vector<O> opts;};
struct Side{
 A h,t,m{};int ell,ng[64]{},nt[64]{},cap[64]{};
 long long halves=0,local=0,basic=0,exact=0,disjoint=0;
 vector<vector<pair<int,int>>> cheap;
 vector<E> es;
 Side(A a,int l):h(a),t(tr(a)),ell(l){
  for(int s=1;s<64;s++){
   int i=lo[s],p=s&(s-1);ng[s]=ng[p]|h[i];nt[s]=nt[p]|t[i];
   cap[s]=min(6-c[s],3-c[s]+c[ng[s]]);
   for(int b=s;b;b&=b-1)cap[s]=min(cap[s],1+c[h[lo[b]]]);
  }
 }
 void setup(const Side& b){
  int ix[6][6];
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(h[i]>>j&1){ix[i][j]=es.size();es.push_back({i,j,{}});}
  for(int i=1;i<64;i++)for(int j=1;j<64;j++){
   int hit=ng[i]&j;if(c[hit]!=1)continue;
   int x=lo[hit],tails=t[x]&i;if(c[tails]!=1)continue;
   for(int w=0;w<=cap[i];w++){
    int u=10-c[i]-c[j]-w;
    if(u>=0&&u<=b.cap[j])es[ix[lo[tails]][x]].opts.push_back({i,j,w,u});
   }
  }
  sort(es.begin(),es.end(),[](auto&a,auto&b){return a.opts.size()<b.opts.size();});
  for(auto&e:es){
   int d[64];fill_n(d,64,7);
   for(auto q:e.opts)d[q.i]=min(d[q.i],q.w);
   cheap.emplace_back();
   for(int s=1;s<64;s++)if(d[s]<7){
    bool dom=false;for(int t=(s-1)&s;t;t=(t-1)&s)if(d[t]<=d[s]){dom=true;break;}
    if(!dom)cheap.back().emplace_back(s,d[s]);
   }
  }
 }
 static bool pack(const vector<uint64_t>& opts,int p,int used){
  if(p==(int)opts.size())return true;
  for(uint64_t a=opts[p];a;a&=a-1){
   int s=__builtin_ctzll(a);if(!(s&used)&&pack(opts,p+1,used|s))return true;
  }
  return false;
 }
 void gen(int i,int ties){
  if(i<6){
   for(int a=0;a<64;a++)if(c[a]==1+c[h[i]]&&!((a>>1)&~a&ties)){
    m[i]=a;gen(i+1,ties&~(a^(a>>1)));
   }
   return;
  }
  A t0=tr(m),d;int support=0,positive=0;
  for(int a=0;a<6;a++){
   d[a]=c[t0[a]]-2;if(d[a]<0||d[a]>3)return;
   if(d[a]){support++;positive|=1<<a;}
  }
  if(support<3)return;
  halves++;
  int z[64],rev[64],fs[64]{};
  z[0]=rev[0]=63;
  for(int s=1;s<64;s++){
   int p=s&(s-1),a=lo[s];
   z[s]=z[p]&m[a];if(c[z[s]]>cap[s])return;
   rev[s]=rev[p]&t0[a];fs[s]=fs[p]+d[a];
   if(6-c[rev[s]]+min(ell,fs[s])<c[s]+3)return;
  }
  local++;
  for(auto&r:cheap){
   bool ok=false;for(auto [s,w]:r)if(c[z[s]]>=w){ok=true;break;}
   if(!ok)return;
  }
  basic++;
  vector<uint64_t> head[6],tail[6];
  for(auto&e:es){
   uint64_t ii=0,ww=0;
   for(auto q:e.opts){
    int avail=z[q.i],need=z[q.i^(1<<e.y)],outside=63^nt[q.j^(1<<e.x)];
    if(c[avail]<q.w)continue;
    // Remove the special head from the column shore. Expansion now
    // forces its in-neighbours to be exactly the complementary rows.
    for(int w=avail;;w=(w-1)&avail){
     if(c[w]==q.w&&(rev[w]&outside)==q.i){
      int missing=need&~w;
      // Likewise, after removing the tail, every missed low column
      // outside W needs an F arc from one of the u low rows.
      if(!(missing&~positive)&&c[missing]<=min(3*q.u,q.u+ell-3)){
       ii|=uint64_t(1)<<q.i;ww|=uint64_t(1)<<w;
      }
     }
     if(!w)break;
    }
   }
   if(!ii)return;
   head[e.x].push_back(ii);tail[e.y].push_back(ww);
  }
  exact++;
  for(int a=0;a<6;a++)if(!pack(head[a],0,0)||!pack(tail[a],0,0))return;
  disjoint++;
 }
};
int main(){
 for(int i=1;i<64;i++){c[i]=__builtin_popcount(i);lo[i]=__builtin_ctz(i);}
 int h;
 while(scanf("%d",&h)==1){
  A a;for(auto&v:a)if(scanf("%d",&v)!=1)return 2;
  Side y(a,h-6),x(tr(a),h-6);y.setup(x);x.setup(y);
  printf("%d",h);
  for(auto s:{&y,&x}){
   s->gen(0,31);
   printf(" %lld %lld %lld %lld %lld",s->halves,s->local,s->basic,s->exact,s->disjoint);
  }
  puts("");fflush(stdout);
 }
}
'''
import time, numpy as np
start=time.monotonic()
rows=list(forest_reps())
assert [sum(r[0]==h for r in rows) for h in (10,11)]==[185,92]
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"a.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"a.cpp"),"-o",str(p/"a")],check=True)
    data=''.join(' '.join(map(str,row))+'\n' for row in rows)
    try:
        out=subprocess.run([str(p/"a")],input=data.encode(),stdout=subprocess.PIPE,timeout=max(1,284-(time.monotonic()-start)),check=True).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b''
    result=[list(map(int,r.split())) for r in out.splitlines() if len(r.split())==11]
    for h in (10,11):
        arr=np.array([r[1:] for r in result if r[0]==h],dtype=np.int64).reshape(-1,2,5)
        counts=arr[:,0,-1]*arr[:,1,-1]
        print("h",h,"finished classes",len(arr),"half totals [margins, local expansion, loose witnesses, saturated-shore witnesses, disjoint witnesses]",arr.sum(axis=(0,1)).tolist(),"classes with both surviving halves",int((counts>0).sum()),"remaining pairs ignoring F",int(counts.sum()),"max per class",int(counts.max(initial=0)))
    print("seconds",round(time.monotonic()-start,1))
```

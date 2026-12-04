```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path
import networkx as nx

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def canonical(q):
    def go(p):
        while True:
            new=[]
            for s in p:
                dic={}
                for v in bits(s):
                    key=tuple((q[v]&c).bit_count() for c in p)
                    dic[key]=dic.get(key,0)|(1<<v)
                new.extend(dic[k] for k in sorted(dic))
            if len(new)==len(p): break
            p=new
        s=min((c for c in p if c&(c-1)),key=int.bit_count,default=0)
        if not s:
            vs=[c.bit_length()-1 for c in p]
            return tuple(sum(1<<j for j,u in enumerate(vs) if q[v]>>u&1) for v in vs)
        i=p.index(s); reps=[]; best=None
        for v in bits(s):
            if any(not((q[u]^q[v])&~((1<<v)|(1<<u))) for u in reps): continue
            reps.append(v); b=1<<v
            k=go(p[:i]+[b,s^b]+p[i+1:])
            if best is None or k<best: best=k
        return best
    return go([(1<<len(q))-1])

eight=set()
for G in nx.graph_atlas_g():
    if len(G)!=7: continue
    q=tuple(sum(1<<u for u in G[v]) for v in G)
    for m in range(128):
        d=m.bit_count()
        if all(x.bit_count()+((m>>i)&1)>=d for i,x in enumerate(q)):
            eight.add(canonical(tuple(x|((m>>i&1)<<7) for i,x in enumerate(q))+(m,)))
assert len(eight)==12346
print("unlabeled order-eight graphs:",len(eight),flush=True)

src=r'''
#include <cstdio>
#include <vector>
#include <cstring>
#include <algorithm>
#include <cassert>
using namespace std;
using M=unsigned;
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
#define EACH(i,m) for(M _##i=(m),i;_##i&&((i=ix(_##i)),true);_##i&=_##i-1)
struct G{
 int n=0; M a[16]={};
 M full()const{return (1u<<n)-1;}
 void edge(int x,int y){a[x]|=1u<<y;a[y]|=1u<<x;}
 void add(M t){int j=n++;EACH(i,t)edge(i,j);}
 M component(M S)const{M f=S&-S,c=f;while(f){M t=0;EACH(i,f)t|=a[i];f=t&S&~c;c|=f;}return c;}
 M fold(M S,bool broad)const{
   for(;;){bool ch=false;
    EACH(v,S){M b=a[v]&S;M test=broad?(S^(1u<<v)):b;
     EACH(u,test)if(!(b&~(a[u]|1u<<u))){S^=1u<<v;ch=true;break;}
     if(ch)break;
    }if(!ch)return S;
   }
 }
 bool path(int x,M av,int l)const{
   M b=a[x]&av;if(l==1)return b;
   EACH(v,b)if(path(v,av&~a[x],l-1))return true;
   return false;
 }
 bool p6()const{for(int x=0;x<n;x++)if(path(x,full()^(1u<<x),5))return true;return false;}
 bool two(M S)const{
   M N[16],W[16][16],Z[16][16],U[16][16];
   EACH(i,S)N[i]=(a[i]|1u<<i)&S;
   EACH(i,S)EACH(j,S)if((W[i][j]=N[i]|N[j])==S)return true;
   for(;;){
    EACH(i,S)EACH(j,S){M z=0;EACH(r,W[i][j])if(!(N[r]&~W[i][j]))z|=1u<<r;Z[i][j]=z;}
    EACH(i,S)EACH(j,S){M z=0;EACH(k,N[i])z|=Z[k][j];U[i][j]=z;}
    bool ch=false;
    EACH(i,S)EACH(j,S){M z=W[i][j];EACH(k,N[j])z|=U[i][k];
      if(z==S)return true;
      if(z!=W[i][j])ch=true;W[i][j]=z;
    }
    if(!ch)return false;
   }
 }
};
struct B256{unsigned long long w[4]={};void put(M u){w[u/64]|=1ull<<(u%64);}
 void join(const B256&z){for(int i=0;i<4;i++)w[i]|=z.w[i];}
 bool has(M u)const{return w[u/64]>>(u%64)&1;}};
struct Tab{M S;int k;unsigned char l[256]; B256 bad[64][16][2];};
int main(){
 vector<Tab> tabs;
 for(M S=0;S<256;S++)if(pc(S)==3||pc(S)==4){
  tabs.emplace_back();auto&b=tabs.back();b.S=S;b.k=pc(S);int k=b.k;
  for(M t=0;t<256;t++){int p=0,j=0;EACH(v,S){p|=((t>>v)&1)<<j;j++;}b.l[t]=p;}
  for(int z=0;z<(1<<(k*(k-1)/2));z++){
   G d;d.n=k;int j=0;for(int u=0;u<k;u++)for(int v=u+1;v<k;v++,j++)if(z>>j&1)d.edge(u,v);
   for(M t=0;t<(1u<<k);t++)for(M v=0;v<(1u<<k);v++)for(int e=0;e<2;e++){
    G q=d;q.add(t);q.add(v|(e<<k));if(k==3)q.add(3u<<k);
    if(q.p6())for(M u=0;u<256;u++)if(b.l[u]==v)b.bad[z][t][e].put(u);
   }
  }
 }
 vector<G> all;G in;in.n=8;while(scanf("%u",&in.a[0])==1){
  for(int i=1;i<8;i++)assert(scanf("%u",&in.a[i])==1);all.push_back(in);
 }
 assert(all.size()==12346);
 // Certify every connected P6-free graph through order 8 is two-cop win.
 // Every smaller connected graph occurs as a component after padding by isolates.
 long long small=0;
 for(auto&d:all)if(!d.p6()){
  for(M R=255;R;){M c=d.component(R);assert(d.two(c));small++;R^=c;}
 }
 printf("verified small component games: %lld\n",small);
 long long cores=0,ct[3][3][3]={};int cap[]={6,7,7},np[]={6,6,7};
 for(auto&d:all){
  if(d.p6())continue;
  bool high=false;for(int i=0;i<8;i++)if(pc(d.a[i])>6)high=true;
  if(high)continue;bool hard=false;
  for(M R=255;R;){M c=d.component(R);if(pc(d.fold(c,false))>1)hard=true;R^=c;}
  if(!hard)continue;cores++;
  vector<int> zs;
  for(auto&b:tabs){int z=0,j=0;EACH(u,b.S)EACH(v,b.S)if(v>u){if(d.a[u]>>v&1)z|=1<<j;j++;}zs.push_back(z);}
  vector<M> ts;bool wild[256]={};M sat6=0,sat5=0;
  for(int v=0;v<8;v++){if(pc(d.a[v])==6)sat6|=1u<<v;if(pc(d.a[v])==5)sat5|=1u<<v;}
  for(M t=1;t<256;t++)if(pc(t)<=6){
   G p=d;p.add(t);p.add(256);if(p.p6())continue;
   ts.push_back(t);
   EACH(x,t)EACH(y,d.a[x]&~t)if(d.a[y]&~t&~d.a[x])wild[t]=true;
  }
  for(unsigned i=0;i<ts.size();i++){M t=ts[i];B256 ban[2];
   for(unsigned k=0;k<tabs.size();k++){
    auto&b=tabs[k];for(int e=0;e<2;e++)ban[e].join(b.bad[zs[k]][b.l[t]][e]);
   }
   for(int jj=int(i)-1;jj<int(ts.size());jj++){
    int s=jj<int(i)?1:2;M u=s==1?0:ts[jj];
    for(int e=0;e<s;e++){
     int flags=0;
     for(int k=0;k<3;k++){
      int empty=np[k]-s;
      if(1+e+pc(t)+empty*wild[t]>cap[k] || (u&&1+e+pc(u)+empty*wild[u]>cap[k]))continue;
      if(cap[k]==6?(((t|u)&sat6)||((t&u)&sat5)):((t&u)&sat6))continue;
      flags|=1<<k;
     }
     if(!flags)continue;
     G q=d;q.add(t);if(s==2)q.add(u|(e<<8));q.add(((1u<<s)-1)<<8);
     M root=q.component(q.full());if(root!=q.full())flags&=~1;
     if(!flags)continue;
     for(int k=0;k<3;k++)if(flags>>k&1)ct[k][s][0]++;
     if(s==2&&ban[e].has(u))continue;
     for(int k=0;k<3;k++)if(flags>>k&1)ct[k][s][1]++;
     // Components without the root are contained in D and were certified above.
     M R=q.full();M rootbit=1u<<(q.n-1);
     if(root!=q.full()){while(!(root&rootbit)){R^=root;root=q.component(R);}}
     M f=q.fold(root,true);if(pc(f)<=8||q.two(f))continue;
     for(int k=0;k<3;k++)if(flags>>k&1)ct[k][s][2]++;
    }
   }
  }
 }
 printf("eligible cores %lld\n",cores);
 for(int k=0;k<3;k++)for(int s=1;s<=2;s++)printf("type %s, active %d: degree/empty-forcing eligible %lld, P6-free %lld, resistant %lld\n",
  k==0?"B (both cases)":k==1?"A (shared)":"A (disjoint)",s,ct[k][s][0],ct[k][s][1],ct[k][s][2]);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"scan.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","scan.cpp","-o","scan"],cwd=p,check=True)
    subprocess.run(["./scan"],cwd=p,input="".join(" ".join(map(str,q))+"\n" for q in sorted(eight)),text=True,check=True)
```

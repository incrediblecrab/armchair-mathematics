```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

# One entire orthant of separator coefficients at once: keep only the
# odd path for a positive coefficient and the even path for a negative
# coefficient. Enumerate lengths upward, pruning a whole box as soon
# as its shortest profile has an actual (7:3)-coloring. This also prunes
# boxes whose shortest profile has odd girth seven, not necessarily nine.
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
aut = [[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
       for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
cy = []
def dfs(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cy.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))))
        elif w>s and w not in path and len(path)<7:
            dfs(s,path+(w,))
for v in G:
    dfs(v,(v,))
posref = tuple(i for i in range(30) if i not in (0,1,15,16))
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
def mask(es): return sum(1<<int(e) for e in es)
jobs = []
for t in range(1,6):
    seen = set()
    for f in it.combinations(range(30),t):
        if f in seen: continue
        seen.update(tuple(sorted(a[e] for e in f)) for a in aut)
        jobs.append((t,mask(f)))
front = [(40,mask(H)),(41,mask(posref)),(42,(1<<30)-1)]
data = "\n".join([" ".join(map(str,e)) for e in E]+[str(len(cy))]+
                 [f"{len(c)} "+" ".join(map(str,c)) for c in cy]+
                 [str(len(front+jobs))]+[f"{i} {x}" for i,x in front+jobs])
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using V=uint64_t;
struct Cycle {U mask;int len;};
vector<Cycle> all,active;
int eu[30],ev[30],adj[12][5],dg[12],as[35],split[35],bad[35];
int L[30],ub[30],assigned[12],distm[35][35];
V compat[9][35],full=(V(1)<<35)-1;
U pos;
bool color(int used,int sp,array<V,12> d){
 if(used==4095)return true;
 int v=-1,sz=99;
 for(int u=0;u<12;u++)if(!(used>>u&1)){
   int q=__builtin_popcountll(d[u]);if(q<sz){v=u;sz=q;}
 }
 V a=d[v];while(a){
   int z=__builtin_ctzll(a);a&=a-1;if(bad[z]&~sp)continue;
   auto f=d;bool ok=true;assigned[v]=z;
   for(int h=0;h<5;h++){
     int e=adj[v][h],u=eu[e]^ev[e]^v;if(used>>u&1)continue;
     f[u]&=compat[L[e]][z];if(!f[u]){ok=false;break;}
   }
   if(ok && color(used|(1<<v),sp|split[z],f))return true;
 }return false;
}
struct Box{array<U,3> needed{};};
vector<Box> boxes;
chrono::steady_clock::time_point start;
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
long long nodes,probes,boxhits,cert,dead,fail;
bool abortjob,globalstop;
double deadline;
void search(array<U,3> x){
 if(abortjob)return;
 if((++nodes&1023)==0 && sec()>deadline){abortjob=true;return;}
 int best=9;U branch=0,free=~x[2];
 for(int e=0;e<30;e++)if(L[e]==ub[e])free &=~(U(1)<<e);
 for(auto c:active){
   int l=c.len+2*(__builtin_popcount(c.mask&x[0])+__builtin_popcount(c.mask&x[1])
                  +__builtin_popcount(c.mask&x[2]));
   if(l<9 && !(c.mask&free)){++dead;return;}
   if(l<best || (l==best && l<9 && __builtin_popcount(c.mask&free)<__builtin_popcount(branch))){
      best=l;branch=c.mask&free;
   }
 }
 if(best>=7){
   for(auto i=boxes.rbegin();i!=boxes.rend();++i)
     if(!(i->needed[0]&~x[0])&&!(i->needed[1]&~x[1])&&!(i->needed[2]&~x[2])){
       ++boxhits;return;
     }
   array<V,12>d;d.fill(full);++probes;
   if(color(0,0,d)){
     Box b;
     for(int e=0;e<30;e++){
       int z=distm[assigned[eu[e]]][assigned[ev[e]]];
       int need=(pos>>e&1)?3-z:z-1;
       for(int a=0;a<need;a++)b.needed[a]|=U(1)<<e;
     }
     for(int a=0;a<3;a++)if(b.needed[a]&~x[a])abort();
     if(boxes.size()>=256)boxes.erase(boxes.begin(),boxes.begin()+128);
     boxes.push_back(b);++cert;return;
   }
   if(best==9){
     ++fail;cout<<"ELIGIBLE SIGNED INTEGRAL FAILURE pos="<<pos<<" lengths";
     for(int l:L)cout<<" "<<l;cout<<endl;abortjob=true;return;
   }
 }
 int old[7],es[7],h=0;
 while(branch && !abortjob){
   int e=__builtin_ctz(branch);branch&=branch-1;
   int t=(L[e]-1)/2; // floor((odd-1)/2) or floor((even-1)/2)
   auto y=x;y[t]|=U(1)<<e;L[e]+=2;search(y);L[e]-=2;
   es[h]=e;old[h++]=ub[e];ub[e]=L[e];
 }
 for(int j=0;j<h;j++)ub[es[j]]=old[j];
}
int main(){
 for(int e=0;e<30;e++){cin>>eu[e]>>ev[e];adj[eu[e]][dg[eu[e]]++]=e;adj[ev[e]][dg[ev[e]]++]=e;}
 int n;cin>>n;while(n--){int l;cin>>l;U c=0;for(int j=0;j<l;j++){int e;cin>>e;c|=U(1)<<e;}
     all.push_back({c,l});}
 int nm=0;for(int z=0;z<128;z++)if(__builtin_popcount((unsigned)z)==3)as[nm++]=z;
 for(int i=0;i<35;i++){
   int h=0,z=as[i];for(int a=0;a<7;a++)for(int b=a+1;b<7;b++,h++){
     if(((z>>a)^(z>>b))&1)split[i]|=1<<h;if(!(z>>a&1)&&(z>>b&1))bad[i]|=1<<h;
   }
   for(int j=0;j<35;j++){
     int d=distm[i][j]=__builtin_popcount((unsigned)(z^as[j]))/2;
     for(int l=1;l<=8;l++)if((l%2)?(3-d<=l/2):(d<=l/2))compat[l][i]|=V(1)<<j;
   }
 }
 int count;cin>>count;start=chrono::steady_clock::now();
 int prev=-1,done=0,part=0;long long sn=0,sc=0,sh=0,sp=0;
 auto stats=[&](){if(prev!=-1)cout<<"stratum="<<prev<<" full_orthants="<<done
   <<" partial="<<part<<" nodes="<<sn<<" integral_witnesses="<<sc
   <<" reused_boxes="<<sh<<" CSPs="<<sp<<" seconds="<<sec()<<endl;};
 while(count--){
   int group;cin>>group>>pos;
   if(prev!=group){stats();prev=group;done=part=0;sn=sc=sh=sp=0;}
   active.clear();boxes.clear();
   for(auto c:all){
     int q=__builtin_popcount(c.mask&pos),l=2*c.len-q;
     if(q%2 && l<9)active.push_back({c.mask,l});
   }
   sort(active.begin(),active.end(),[](auto a,auto b){return a.len<b.len;});
   for(int e=0;e<30;e++){L[e]=(pos>>e&1)?1:2;ub[e]=L[e]+6;}
   nodes=probes=boxhits=cert=dead=fail=0;abortjob=false;
   deadline=min(231.,sec()+(group>=40?4.:12.));search({});
   sn+=nodes;sc+=cert;sh+=boxhits;sp+=probes;
   if(!abortjob)++done;else ++part;
   if(fail || sec()>230)break;
 }
 stats();
}'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"orth.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"orth.cpp"),"-o",str(p/"orth")],check=True)
    subprocess.run([str(p/"orth")],input=data,text=True,check=True)
```

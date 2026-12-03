```python
from pathlib import Path
import base64, zlib, tempfile, subprocess, shutil
import numpy as np

encoded = """c-rk&O|pX^45rh0<1*8QCvoA@Q*aiR@95Mj;gOg?ZAY=bhH)4P<nK!Y#(XyUk@nJq^a{UZ|6YEa1s5++Zr{=KYwI{2P2Yd5m(>2$|E>H%srpRyuf;_=|4I08Uu)G%N$=iv)vSw}{(kG_Ib6=x$Bs@g4k^C44uN94jHht{4{PO-_;Y#uT-fh%aD9OfIJkV2%k(_UuU#J)H_2bI-=iOfx`F>ZKCj|}>a_FR&a>g7<>{hcSidO6c`YtdTrm%DWa~x9Ba$ziAL=jGxv2|_SNb@QAL5e6kK8ZdsT?L(%V#Z57xH}g%-_fDlW<wwKdio^9$@RWaZ&D5OjquA>E4fWK*1#=Po9f*!h7=HdyjP^iT5?+`;r|=%Ew=DiXK_sHBe{f4YxpOS9iT#a=0(;rg5{zQu_u=&Of|(d{`^4p>lpkO6#R*nrs|gZ>RkO^wZq7?X*6adG7mpy<>4f|D)ew*7}6n5A<~->MiJ3*Eg~+t&bF!<vZCq@?P^!<&*!&w?^XM0kf<yng"""
leaf = np.frombuffer(zlib.decompress(base64.b85decode(encoded)), "<u8").reshape(14,51)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t; using V=uint32_t;
using Rel=array<U,51>; using Ids=array<int,51>;
const V all=~V(0);
int L[]={0,1,2,6,5}, R[]={0,5,6,3,4}, O[]={0,1,2,3,4}, H[]={2,3,6};
int adj[7]={}, col[1024][5],wi[1024],rep[51], pw[10][51],pm[10][32], dl[32],dr[32], orderw[51];
bool rich[51]; V downset[32]; U full[51];
int pc(int v){return __builtin_popcount(v);}
int pos(int g,int j){return (g/2+(g%2?-j:j)+5)%5;}
struct Q{
 int out,l,r,done[2][2][2]{},need[2][2][2]{};
 bool rain;
 unordered_map<U,U> cache[2];
};
vector<Q> qs;
void init(){
 int n=0;
 for(int k=0;k<1024;k++){
  int z=k,m[4]={-1,-1,-1,-1},a=0,w=0;bool proper=true;
  for(int j=4;j>=0;j--){col[k][j]=z%4;z/=4;}
  for(int j=0;j<5;j++){
   int c=col[k][j];if(m[c]<0)m[c]=a++;w=w*4+m[c];
   if(c==col[k][(j+4)%5])proper=false;
  }
  if(k==w){wi[k]=n;rep[n]=k;rich[n++]=proper&&a==3;}
  else wi[k]=wi[w];
 }
 assert(n==51);
 for(int i=0;i<51;i++){
  orderw[i]=i; full[i]=rich[i]?~U(0):U(all);
  for(int g=0;g<10;g++){
   int z=0;for(int j=0;j<5;j++)z=4*z+col[rep[i]][pos(g,j)];pw[g][i]=wi[z];
  }
 }
 stable_sort(orderw,orderw+51,[](int i,int j){return rich[i]>rich[j];});
 for(int d=0;d<32;d++){
  for(int s=d;;s=(s-1)&d){downset[d]|=V(1)<<s;if(!s)break;}
  for(int j=0;j<5;j++)if(d>>j&1){dl[d]|=1<<L[j];dr[d]|=1<<R[j];}
  for(int g=0;g<10;g++)for(int j=0;j<5;j++)if(d>>pos(g,j)&1)pm[g][d]|=1<<j;
 }
 auto cycle=[](int*p,int n){for(int i=0;i<n;i++){
  int u=p[i],v=p[(i+1)%n];adj[u]|=1<<v;adj[v]|=1<<u;
 }};
 cycle(L,5);cycle(R,5);cycle(O,5);cycle(H,3);
 for(int w=0;w<51;w++)for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  int c[7];copy(col[rep[w]],col[rep[w]]+5,c);c[5]=x;c[6]=y;
  auto word=[&](int*p){int a=0;for(int i=0;i<5;i++)a=4*a+c[p[i]];return wi[a];};
  auto spare=[&](int*p){int a=0;for(int i=0;i<5;i++)a|=1<<c[p[i]];return 15^a;};
  Q q{};q.out=w;q.l=word(L);q.r=word(R);q.rain=pc((1<<c[2])|(1<<c[3])|(1<<c[6]))==3;
  int sl=spare(L),sr=spare(R),so=spare(O);
  for(int g=0;g<2;g++) for(int a=0;a<2;a++) for(int b=0;b<2;b++){
   int m[7]={};
   for(int v=0;v<7;v++)for(int u=0;u<7;u++)if(adj[v]>>u&1)m[v]|=1<<c[u];
   if(g)for(int v:H)m[v]=15;
   if(a)for(int v:L)m[v]|=sl;
   if(b)for(int v:R)m[v]|=sr;
   for(int v=0;v<7;v++){
    if(pc(m[v])>=3)q.done[g][a][b]|=1<<v;
    if(v<5 && !(m[v]&so))q.need[g][a][b]|=1<<v;
   }
  }
  qs.push_back(move(q));
 }
}
V perm(V z,int g){
 if(!z || z==all)return z;V h=0;
 while(z){h|=V(1)<<pm[g][__builtin_ctz(z)];z&=z-1;}return h;
}
Rel rot(const Rel&a,int g){
 Rel b{};for(int i=0;i<51;i++)b[pw[g][i]]=U(perm(a[i],g))|(U(perm(a[i]>>32,g))<<32);return b;
}
struct Max{int s,l,r;};
unordered_map<U,int> ids;vector<vector<Max>> choices;
int encode(U h){
 auto it=ids.find(h);if(it!=ids.end())return it->second;
 int id=choices.size();ids[h]=id;choices.emplace_back();
 for(int s=0;s<2;s++){
  V z=h>>(32*s);
  for(int d=0;d<32;d++)if(z&(V(1)<<d)){
   if(!s && ((h>>(32+d))&1))continue;
   bool max=true;
   for(int i=0;i<5;i++)if(!(d>>i&1) && (z&(V(1)<<(d|(1<<i)))))max=false;
   if(max)choices[id].push_back({s,dl[d],dr[d]});
  }
 }
 return id;
}
Ids encode(const Rel&a){Ids v{};for(int w=0;w<51;w++)v[w]=encode(a[w]);return v;}
U rule(Q&q,int a,int b,int g){
 U key=(U(a)<<32)|U(b);auto &cache=q.cache[g];auto it=cache.find(key);
 if(it!=cache.end())return it->second;
 U out=0;
 for(auto l:choices[a])for(auto r:choices[b]){
  int D=q.done[g][l.s][r.s]|l.l|r.r;
  if((D&96)!=96)continue;
  U subset=downset[D&31];out|=subset;
  if(rich[q.out] && !(q.need[g][l.s][r.s]&~D))out|=subset<<32;
  if(out==full[q.out])break;
 }
 return cache.emplace(key,out).first->second;
}
Rel join(const Ids&a,const Ids&b,int g){
 Rel h{};
 for(auto&q:qs){
  if((g && !q.rain) || h[q.out]==full[q.out] || !a[q.l] || !b[q.r])continue;
  h[q.out]|=rule(q,a[q.l],b[q.r],g);
 }
 return h;
}
int countf(const Rel&a){int n=0;for(U h:a)n+=int((h>>31)&1);return n;}
bool covers(const Rel&a,const Rel&b){
 for(int i:orderw)if(b[i]&~a[i])return false;return true;
}
struct Node{Rel r;string desc;};
vector<Node> live;
bool has(const Rel&a,const vector<Node>&list){
 for(const Node&f:list)if(covers(a,f.r))return true;return false;
}
bool add(const Rel&a,const string&desc){
 if(has(a,live))return false;
 for(int g=0;g<10;g++){
  Rel b=rot(a,g);if(has(b,live))continue;
  live.erase(remove_if(live.begin(),live.end(),[&](const Node&f){return covers(f.r,b);}),live.end());
  live.push_back({b,g?("p"+to_string(g)+"("+desc+")"):desc});
 }
 return true;
}
int main(){
 init();assert(encode(U(0))==0);
 for(int i=0;i<14;i++){
  Rel a;for(auto&h:a){unsigned long long z;if(scanf("%llu",&z)!=1)abort();h=z;}
  add(a,"l"+to_string(i));
 }
 printf("leaf oriented antichain %zu\n",live.size());fflush(stdout);assert(live.size()==72);
 auto start=chrono::steady_clock::now();
 for(int depth=1;depth<=20;depth++){
  auto last=live;vector<Ids> c;
  for(auto&n:last)c.push_back(encode(n.r));
  int changed=0,ct=0,contained[2]={},zero[2]={},mn[2]={52,52};
  string worst[2];
  bool timeout=false;
  for(int i=0;i<int(c.size())&&!timeout;i++)for(int j=0;j<int(c.size())&&!timeout;j++)
   for(int g=0;g<2;g++){
    Rel h=join(c[i],c[j],g);
    int nf=countf(h);
    string desc=to_string(g)+"("+last[i].desc+","+last[j].desc+")";
    if(nf<mn[g]){mn[g]=nf;worst[g]=desc;}
    zero[g]+=(nf==0);contained[g]+=has(h,last);changed+=add(h,desc);ct++;
    if((ct%2048)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>150)timeout=true;
   }
  printf("depth %d tested %d / %zu live %zu new orbits %d input-contained %d %d zero %d %d min-finished %d %d\n",
         depth,ct,2*c.size()*c.size(),live.size(),changed,contained[0],contained[1],zero[0],zero[1],mn[0],mn[1]);
  printf("examples at minima: %s ; %s\n",worst[0].c_str(),worst[1].c_str());fflush(stdout);
  if(!changed || timeout || zero[0] || zero[1])break;
 }
 set<Rel> reps;for(auto&n:live){Rel a=n.r;for(int g=1;g<10;g++)a=min(a,rot(n.r,g));reps.insert(a);}
 int mn=52,mx=0;for(auto&a:reps){mn=min(mn,countf(a));mx=max(mx,countf(a));}
 printf("remaining orbits %zu finished range %d..%d\n",reps.size(),mn,mx);
}
'''
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"branch.cpp";exe=Path(td)/"branch"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data="\n".join(" ".join(map(str,row)) for row in leaf).encode()
    subprocess.run([str(exe)],input=data,check=True)
```

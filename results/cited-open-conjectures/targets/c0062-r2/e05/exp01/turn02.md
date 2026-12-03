```python
from pathlib import Path
import subprocess, sys, time
r = Path("/home/runner/work/_temp/w/mac13-vglv9sfk")
exec((r/"core.py").read_text())
prefix = sorted({a[:j] for a in P for j in range(len(a)+1)}, key=lambda a:(sum(a),a))
idx = {a:i for i,a in enumerate(prefix)}
(r/"states").write_text(str(len(prefix))+"\n"+"\n".join(f"{idx[a[:-1]]} {a[-1]}" for a in prefix[1:])+"\n"+" ".join(str(idx[a]) for a in P))
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Poly {int lo=0; vector<uint64_t> v;};
struct Edge {int to,shift;};
int main(int argc,char**argv){
 constexpr int n=13,U=1<<n;
 vector<int> row(n),col(n),attack(n),below(n),arm(n),leg(n);
 int z=0,R=argc-1,B=0;
 vector<int> w(R);
 for(int i=0;i<R;i++){w[i]=stoi(argv[i+1]); B+=i*w[i];}
 int stride=B+1;
 // French diagram: bottom row first in storage, but upper rows are read first.
 for(int i=0;i<R;i++)for(int j=0;j<w[i];j++){row[z]=i;col[z++]=j;}
 assert(z==n);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){
   int h=row[x]-row[y],d=col[y]-col[x];
   if((h==0 && d>0)||(h==1 && d<0))attack[x]|=1<<y;
   if(h==1 && d==0)below[x]=1<<y;
   if(h==0 && d>0)arm[x]++;
   if(h<0 && d==0)leg[x]++;
 }
 vector<vector<int>> masks(n+1); vector<int> rank(U);
 for(int s=0;s<U;s++){auto &g=masks[__builtin_popcount(s)];rank[s]=g.size();g.push_back(s);}
 int M; ifstream in("states"); in>>M; assert(in);
 vector<int> par(M),num(M),sz(M),uses(M);
 for(int i=1;i<M;i++){in>>par[i]>>num[i];sz[i]=sz[par[i]]+num[i];uses[par[i]]++;}
 vector<vector<vector<Edge>>> edges(U,vector<vector<Edge>>(n+1));
 vector<vector<int>> delta(n,vector<int>(U));
 for(int x=0;x<n;x++)for(int t=0;t<U;t++)
   delta[x][t]=stride*__builtin_popcount(attack[x]&t)+((below[x]&t)?leg[x]+1-stride*arm[x]:0);
 for(int s=1;s<U;s++)for(int d=s;d;d=(d-1)&s){
   int t=s^d, shift=0;
   for(int v=d;v;v&=v-1)shift+=delta[__builtin_ctz(v)][t];
   edges[s][__builtin_popcount(d)].push_back({rank[t],shift});
 }
 vector<vector<Poly>> F(M); F[0].resize(1); F[0][0].v={1};
 for(int i=1;i<M;i++){
   auto &prev=F[par[i]]; auto &dest=F[i]; dest.resize(masks[sz[i]].size());
   for(int s:masks[sz[i]]){
     auto &out=dest[rank[s]];
     auto &ed=edges[s][num[i]];
     int lo=1<<29,hi=-(1<<29);
     for(auto e:ed){auto &p=prev[e.to];int b=p.lo+e.shift;lo=min(lo,b);hi=max(hi,b+(int)p.v.size());}
     out.lo=lo;out.v.assign(hi-lo,0);
     for(auto e:ed){auto &p=prev[e.to];auto *a=out.v.data()+(p.lo+e.shift-lo);
       for(size_t j=0;j<p.v.size();j++)a[j]+=p.v[j];
     }
   }
   if(--uses[par[i]]==0)vector<Poly>().swap(prev);
 }
 int i;
 while(in>>i){
   const auto &p=F[i][0];
   for(int j=0;j<(int)p.v.size();j++)if(p.v[j]){
     int e=j+p.lo;assert(e>=0);
     // H = t^n(lambda) Htilde(q,1/t).
     cout<<e/stride<<','<<B-e%stride<<','<<p.v[j]<<' ';
   }
   cout<<'\n';
 }
}
'''
(r/"hhl.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","hhl.cpp","-o","hhl"],cwd=r,check=True)
from math import factorial,prod
start=time.monotonic()
for i,a in enumerate(P):
    dest=r/f"h{i}"
    if dest.exists(): continue
    text=subprocess.check_output([str(r/"hhl"),*map(str,a)],cwd=r,text=True)
    lines=text.splitlines()
    assert len(lines)==len(P)
    for m,line in zip(P,lines):
        terms=[tuple(map(int,x.split(","))) for x in line.split()]
        assert sum(v for u,b,v in terms)==factorial(13)//prod(factorial(s) for s in m)
        assert all(0<=u<=arms(a) and 0<=b<=stat(a) for u,b,v in terms)
    dest.write_text(text)
    if time.monotonic()-start>215: break
print("completed HHL columns:",len(list(r.glob("h[0-9]*"))),"of",len(P),"seconds",round(time.monotonic()-start,1))
print("first HHL column, first three monomial coordinates:",(r/"h0").read_text().splitlines()[:3])
```

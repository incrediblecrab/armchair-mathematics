```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int ct(U x){return __builtin_ctzll(x);}
struct Pair { U a=0,b=0; };
Pair both(Pair x, Pair y){return {x.a&y.a,x.b&y.b};}
bool meets(Pair x,Pair y){auto z=both(x,y); return z.a||z.b;}
void put(Pair &p,int i){if(i<64)p.a|=U(1)<<i;else p.b|=U(1)<<(i-64);}

int main(){
  for(int m=4;m<=6;m++){
    const int n=1<<m, p=11-m, K=1<<p;
    vector<int> V,idx(n,-1);
    for(int x=1;x<n;x++) if(pc(x)>1){idx[x]=V.size();V.push_back(x);}
    const int M=V.size();
    int C[60][9]={};
    for(int i=0;i<=M;i++){
      C[i][0]=1;
      for(int j=1;j<=p && j<=i;j++)C[i][j]=(i?C[i-1][j-1]+C[i-1][j]:0);
    }
    auto rankmask=[&](U x){
      int t=0,j=1;
      while(x){int i=ct(x);x&=x-1;t+=C[i][j++];}
      return t;
    };
    // Generators on presentations containing the ordered standard affine frame.
    vector<array<U,60>> perm;
    vector<int> exchange(M,-1);
    auto gen=[&](auto image){
      array<U,60> row{};
      for(int i=0;i<M;i++){
        int j=idx[image(V[i])];assert(j>=0);
        row[i]=U(1)<<j;
      }
      perm.push_back(row);
    };
    gen([&](int w){return w ^ (pc(w>>1)%2==0);}); // swap 0,e0
    for(int j=0;j<m-1;j++)gen([&](int w){
      return w ^ ((((w>>j)^(w>>(j+1)))&1)*(3<<j));
    });
    for(int i=0;i<M;i++)if(V[i]&1){
      int v=V[i];exchange[i]=perm.size();
      gen([&](int w){return (w==v || !(w&1))?w:w^(v^1);});
    }
    vector<Pair> perp(K);
    for(int u=0;u<K;u++)for(int a=0;a<K;a++)if(!(pc(u&a)&1))put(perp[u],a);
    vector<unsigned char> seen(C[M][p]);
    long long covered=0,exceptions=0,exc_orbits=0,orbits=0;
    int ordinal=0;
    for(U seed=(U(1)<<p)-1;seed<(U(1)<<M);){
      U rep=seed,low=seed&-seed,next=seed+low;
      seed=next|(((seed^next)/low)>>2);
      int id=ordinal++;
      if(seen[id])continue;
      assert(rankmask(rep)==id);
      vector<U> bfs{rep};seen[id]=1;
      for(size_t h=0;h<bfs.size();h++){
        int pos[8],active[16],ng=m;
        for(int j=0;j<m;j++)active[j]=j;
        U z=bfs[h];
        for(int j=0;j<p;j++){
          int i=ct(z);z&=z-1;pos[j]=i;
          if(exchange[i]>=0)active[ng++]=exchange[i];
        }
        for(int j=0;j<ng;j++){
          const auto &mapp=perm[active[j]];
          U y=0;for(int k=0;k<p;k++)y|=mapp[pos[k]];
          int ri=rankmask(y);
          if(!seen[ri]){seen[ri]=1;bfs.push_back(y);}
        }
      }
      orbits++;covered+=bfs.size();
      vector<int> H{0};
      for(int j=0;j<m;j++)H.push_back(1<<j);
      for(U z=rep;z;z&=z-1)H.push_back(V[ct(z)]);
      int sum[4096]={};
      U layers[13]={};
      for(int b=0;b<4096;b++){
        if(b)sum[b]=sum[b&(b-1)]^H[ct(b)];
        layers[pc(b)]|=U(1)<<sum[b];
      }
      U full=~U(0)>>(64-n);
      Pair good;
      // Even XOR-zero masks a form a p-dimensional binary space. Its
      // coordinates are the p freely chosen bits on the non-frame points.
      for(int a=0;a<K;a++){
        int b=a<<(m+1);
        b|=sum[b]<<1;
        b|=pc(b)&1;
        assert(sum[b]==0 && !(pc(b)&1));
        if(layers[pc(b)/2]==full)put(good,a);
      }
      // In six actual cube coordinates, making the carry of a consistent
      // with the row dependencies imposes <=6-m linear equations on a:
      // each dependency D gives a dot (sum of rows in D / 2) = 0 mod 2.
      // If every codimension-(6-m) subspace meets good, some a works in
      // EVERY realization. For that a, choose c of weight |a|/2 and the
      // prescribed XOR; x=a+2*(1-c) has weight 24 and sum 0 modulo 4.
      bool fail=false;
      if(K-pc(good.a)-pc(good.b)>=32){
        if(m==6)fail=!meets(good,perp[0]);
        if(m==5)for(int u=1;u<K && !fail;u++)fail=!meets(good,perp[u]);
        if(m==4)for(int u=1;u<K && !fail;u++)for(int v=u+1;v<K && !fail;v++)
          fail=!meets(good,both(perp[u],perp[v]));
      }
      if(fail){
        exceptions+=bfs.size();exc_orbits++;
        printf("residual m=%d frame_presentations=%zu H=",m,bfs.size());
        for(int v:H)printf("%d,",v);
        printf(" full_layers=");
        for(int j=0;j<=6;j++)if(layers[j]==full)printf("%d,",j);
        puts("");
      }
    }
    assert(ordinal==C[M][p] && covered==ordinal);
    printf("rank=%d presentations=%lld affine_orbits=%lld residual_presentations=%lld residual_orbits=%lld\n",
           m,covered,orbits,exceptions,exc_orbits);fflush(stdout);
  }
}
"""
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"a.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(path/"a.cpp"),"-o",str(path/"a")],check=True)
        subprocess.run([str(path/"a")],check=True,timeout=265)
```

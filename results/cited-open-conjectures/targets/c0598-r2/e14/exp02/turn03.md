```python
from pathlib import Path
import pickle, shutil, subprocess, time
work=next(p.parent for p in Path(".").glob("p6_d6_fixed_*/D.pkl"))
exec((work/"lib.py").read_text())
D=pickle.loads((work/"D.pkl").read_bytes())
print("cores",len(D),"compiler",shutil.which("g++") or shutil.which("clang++"),flush=True)
common=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
#include <cstring>
using namespace std;
using M=unsigned;
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
#define LOOP(i,s) for(M _##i=(s),i; _##i && ((i=ix(_##i)),true); _##i&=_##i-1)
struct Graph {
  int n=0; M a[24]={};
  M full()const{return (1u<<n)-1;}
  void edge(int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;}
  void add(M t){int j=n++; LOOP(i,t)edge(i,j);}
  M comp(M S) const {
    M f=S&-S,c=f;
    while(f){M z=0;LOOP(i,f)z|=a[i];f=z&S&~c;c|=f;}
    return c;
  }
  bool haspath(int v,M av,int left)const{
    M nb=a[v]&av;
    if(left==1)return nb;
    LOOP(i,nb)if(haspath(i,av&~a[v],left-1))return true;
    return false;
  }
  bool p6() const{
    for(int i=0;i<n;i++)if(haspath(i,full()^(1u<<i),5))return true;
    return false;
  }
  M folded(M S) const{
    for(;;){
      bool changed=false;
      LOOP(i,S){
        M b=(a[i]|1u<<i)&S;
        LOOP(j,a[i]&S)if(!(b&~(a[j]|1u<<j))){
          S^=1u<<i;changed=true;break;
        }
        if(changed)break;
      }
      if(!changed)return S;
    }
  }
  bool guardwin()const{
    for(int i=0;i<n;i++){
      M S=full()&~(a[i]|1u<<i);
      while(S){M c=comp(S);if(pc(folded(c))>1)break;S^=c;}
      if(!S)return true;
    }
    return false;
  }
  bool two()const{
    M N[24],W[24][24],Z[24][24],U[24][24],F=full();
    for(int i=0;i<n;i++)N[i]=a[i]|1u<<i;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
      if((W[i][j]=N[i]|N[j])==F)return true;
    while(true){
      for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        M m=0;for(int r=0;r<n;r++)if(!(N[r]&~W[i][j]))m|=1u<<r;
        Z[i][j]=m;
      }
      for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        M m=0;LOOP(k,N[i])m|=Z[k][j];U[i][j]=m;
      }
      bool ch=false;
      for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        M m=W[i][j];LOOP(k,N[j])m|=U[i][k];
        if(m==F)return true;
        if(m!=W[i][j])ch=true;
        W[i][j]=m;
      }
      if(!ch)return false;
    }
  }
};
bool wild(const Graph&d,M t){
  LOOP(x,t) LOOP(y,d.a[x]&~t) if(d.a[y]&~t&~d.a[x])return true;
  return false;
}
'''
(work/"common.h").write_text(common)
src=r'''
#include "common.h"
int main(int argc,char**argv){
  FILE *in=fopen(argv[1],"r"),*out=fopen(argv[2],"w");int id,nm;
  // Three residual types: B on the h side; A on the g side with/without w.
  const int cap[]={6,7,7}, petals[]={6,6,7};
  long long ct[3][3][4]={};
  while(fscanf(in,"%d",&id)==1){
    Graph d;d.n=8;for(int i=0;i<8;i++)fscanf(in,"%u",&d.a[i]);
    fscanf(in,"%d",&nm);vector<M> ts(nm);for(auto&t:ts)fscanf(in,"%u",&t);
    vector<M> comps;for(M S=255;S;){M c=d.comp(S);comps.push_back(c);S^=c;}
    bool w[256];for(auto t:ts)w[t]=wild(d,t);
    for(int s=1;s<=2;s++)for(int i=0;i<nm;i++)
     for(int j=(s==1?i:i);j<(s==1?i+1:nm);j++){
      M t=ts[i],u=s==2?ts[j]:0;
      bool conn=true;for(M c:comps)if(!(c&(t|u)))conn=false;
      if(!conn)continue;
      for(int e=0;e<=(s==2);e++){
        int valid=0;
        for(int k=0;k<3;k++){
          int b=1+e,empty=petals[k]-s;
          if(b+pc(t)+empty*w[t]>cap[k] || (u&&b+pc(u)+empty*w[u]>cap[k]))continue;
          bool ok=true;
          for(int v=0;v<8;v++)if(pc(d.a[v])+((t>>v)&1)+((u>>v)&1)>unsigned(cap[k]))ok=false;
          if(ok){valid|=1<<k;ct[k][s][0]++;}
        }
        if(!valid)continue;
        Graph q=d;q.add(t);if(s==2)q.add(u|(e<<8));q.add(((1u<<s)-1)<<8);
        if(q.p6())continue;
        for(int k=0;k<3;k++)if(valid>>k&1)ct[k][s][1]++;
        if(q.guardwin())continue;
        for(int k=0;k<3;k++)if(valid>>k&1)ct[k][s][2]++;
        if(q.two())continue;
        for(int k=0;k<3;k++)if(valid>>k&1)ct[k][s][3]++;
        fprintf(out,"%d %d %u %u %d %d\n",id,s,t,u,e,valid);
      }
    }
  }
  for(int k=0;k<3;k++)for(int s=1;s<=2;s++){
    printf("cap=%d petals=%d nonempty=%d eligible/P6free/no-fixed-guard-win/two-cop-resistant:",cap[k],petals[k],s);
    for(auto count:ct[k][s])printf(" %lld",count);puts("");
  }
}
'''
(work/"skeleton.cpp").write_text(src)
with (work/"cores.txt").open("w") as f:
    for i,q in enumerate(D):
        ts=[m for m in legal(q) if 0<m.bit_count()<=6]
        print(i,*q,len(ts),*ts,file=f)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-std=c++17","skeleton.cpp","-o","skeleton"],cwd=work,check=True)
subprocess.run(["./skeleton","cores.txt","s2.txt"],cwd=work,check=True)
print("resistant examples (core id, s, masks, edge, type flags)",(work/"s2.txt").read_text().splitlines()[:8])
```

```python
from itertools import combinations
from functools import lru_cache
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

@lru_cache(None)
def norm(t):
    g = gcd(*t)
    u = tuple(x//g for x in t)
    return min(u, tuple(u[-1]-x for x in reversed(u)))

def canon(t):
    return norm(tuple(x-t[0] for x in t))

P = sorted({norm((0,*c)) for c in combinations(range(1,19),4)})
# Global coverage test: can ANY 13-support have just one distinct
# short class, even if classes of span <18 are permitted?
# Partition [0,56] both into three consecutive blocks of 19 and
# into three residue classes modulo 3. Each partition forces a
# five-subset in one part. In a singleton model both seeds have
# the same canonical class. Enumerate all such pairs exactly.
lines = [str(len(P))]
for p in P:
    embeddings = sorted({
        sum(1<<(a+d*x) for x in v)
        for v in (p,tuple(p[-1]-x for x in reversed(p)))
        for d in range(1,56//p[-1]+1)
        for a in range(57-d*p[-1])
    })
    lines.append(str(len(embeddings))+" "+" ".join(map(str,embeddings)))

src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=uint64_t;
const U ALL=(U(1)<<57)-1;
int ch[58][5],pts[14],owner;
U bans[400000],ap[57][57][57],row[3],col[3],hit;
std::vector<std::vector<U>> emb,rows,cols;
long long tested,nodes;
int pop(U m){return __builtin_popcountll(m);}
int low(U m){return __builtin_ctzll(m);}
U bit(int x){return U(1)<<x;}
void sw(int&a,int&b){if(a>b)std::swap(a,b);}
int id(int a,int b,int c,int d){
  sw(a,b);sw(c,d);sw(a,c);sw(b,d);sw(b,c);
  return a+ch[b][2]+ch[c][3]+ch[d][4];
}
void mark(U m,bool set){
  for(U z=m;z;z&=z-1){
    U r=z&-z,t=m^r; int v[4];
    for(int&i:v){i=low(t);t&=t-1;}
    U& B=bans[id(v[0],v[1],v[2],v[3])];
    if(set)B|=r;else B&=~r;
  }
}
U extend(int n,int x,U av){
  for(int i=0;i<n;++i)for(int j=0;j<i;++j){
    av&=~ap[x][pts[i]][pts[j]];
    for(int k=0;k<j;++k)
      av&=~bans[id(x,pts[i],pts[j],pts[k])];
  }
  pts[n]=x;
  return av&~bit(x);
}
bool dfs(int n,U m,U av){
  ++nodes;
  if(n==13){hit=m;return true;}
  while(pop(av)>=13-n){
    int x=low(av);av&=av-1;
    U nex=extend(n,x,av);
    if(dfs(n+1,m|bit(x),nex))return true;
  }
  return false;
}
int main(){
  int N;if(std::scanf("%d",&N)!=1)return 1;
  for(int i=0;i<58;++i){
    ch[i][0]=1;
    if(i)for(int j=1;j<=4;++j)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];
  }
  for(int x=0;x<57;++x){row[x%3]|=bit(x);col[x/19]|=bit(x);}
  for(int d=1;d<=18;++d)for(int a=0;a+3*d<=56;++a){
    int v[4]={a,a+d,a+2*d,a+3*d};
    do {ap[v[0]][v[1]][v[2]]|=bit(v[3]);}
    while(std::next_permutation(v,v+4));
  }
  emb.resize(N);rows.resize(N);cols.resize(N);
  for(int p=0;p<N;++p){
    int k;if(std::scanf("%d",&k)!=1)return 2;
    while(k--){
      unsigned long long m;if(std::scanf("%llu",&m)!=1)return 3;
      emb[p].push_back(m);mark(m,true);
      for(int j=0;j<3;++j){
        if(!(m&~row[j]))rows[p].push_back(m);
        if(!(m&~col[j]))cols[p].push_back(m);
      }
    }
  }
  int successes=0;
  for(int p=0;p<N;++p){
    for(U t:emb[p])mark(t,false);
    hit=0;
    for(U r:rows[p]){
      if(hit)break;
      for(U c:cols[p]){
        ++tested;
        U seed=r|c|1,av=ALL;int n=0;
        for(U t=seed;t;t&=t-1){
          int x=low(t);
          if(!(av&bit(x))){n=-1;break;}
          av=extend(n++,x,av);
        }
        if(n>=0 && dfs(n,seed,av))break;
      }
    }
    if(hit){
      std::printf("H %d %llu\n",p,(unsigned long long)hit);
      ++successes;
    }
    for(U t:emb[p])mark(t,true);
  }
  std::printf("T %d %d %lld %lld\n",N,successes,tested,nodes);
}
"""
with TemporaryDirectory() as td:
    source,exe=Path(td)/"coverage.cpp",Path(td)/"coverage"
    source.write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-march=native",
                    str(source),"-o",str(exe)],check=True)
    data=subprocess.check_output([str(exe)],input="\n".join(lines).encode(),timeout=225)
out=data.decode().splitlines()
print("Global singleton search (classes, attainable, seed pairs checked, DFS calls):",out[-1])
for line in out[:-1]:
    _,i,m=line.split()
    S=tuple(j for j in range(57) if int(m)>>j&1)
    E={p for t in combinations(S,5) if (p:=canon(t))[-1]<=18}
    assert len(S)==13 and E=={P[int(i)]}
    assert all(canon(t)!=(0,1,2,3) for t in combinations(S,4))
    print("Attainable singleton class and witness:",P[int(i)],S)
```

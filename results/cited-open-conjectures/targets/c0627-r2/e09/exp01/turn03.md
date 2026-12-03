```python
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from collections import Counter
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path
import numpy as np

def pack(x):
    return base64.b85encode(zlib.compress(json.dumps(x,separators=(",",":")).encode(),9)).decode()

# Rebuild the nine-point seeds within this run; print a portable copy.
W=np.array(list(product(range(3),repeat=9)),dtype=np.int16)
W3,W6=(W[W.sum(1)==j] for j in (3,6))
def open9(V):
    s=W3@V%3
    if np.any(np.all(s==2*V.sum(0)%3,axis=1)): return False
    a=W3[(s==0).all(1)]
    if not len(a): return True
    b=W6[(W6@V%3==0).all(1)]
    return not any(np.any(np.all(a+v<=2,axis=1)) or
                   np.any(np.all(b+v<=2,axis=1)) for v in a)
seeds=[]
for r in (3,4,5):
    n,b,t=3**r,r+1,8-r
    pw=3**np.arange(r,dtype=np.int32)
    V=(np.arange(n)[:,None]//pw)%3
    H=np.column_stack(((1-V.sum(1))%3,V)).astype(np.int16)
    frame=(0,*map(int,pw))
    perm=np.array(list(permutations(range(b))))
    maps=(H[:,perm[:,1:]].transpose(1,0,2)@pw).astype(np.int16)
    bases=np.array(list(combinations(range(9),b)))
    rest=np.array([sorted(set(range(9))-set(row)) for row in bases])
    J=np.arange(len(bases))
    tables=[np.array([comb(i+j,j+1) for i in range(n)],dtype=np.int64) for j in range(t)]
    seen=np.zeros(comb(n+t-1,t),dtype=bool)
    mass=0
    for extra in combinations_with_replacement(range(n),t):
        key=sum(int(tables[j][x]) for j,x in enumerate(extra))
        if seen[key]: continue
        pts=np.array(frame+extra)
        M=np.concatenate((H[pts[bases]].transpose(0,2,1),H[pts[rest]].transpose(0,2,1)),axis=2)
        ok=np.ones(len(bases),dtype=bool)
        for k in range(b):
            piv=k+(M[:,k:,k]!=0).argmax(axis=1)
            ok&=M[J,piv,k]!=0
            tmp=M[J,piv,:].copy()
            M[J,piv,:]=M[:,k,:]
            M[:,k,:]=tmp
            M[:,k,:]=M[:,k,:]*M[:,k,k,None]%3
            f=M[:,:,k].copy()
            f[:,k]=0
            M=(M-f[:,:,None]*M[:,None,k,:])%3
        coords=(M[ok,1:,b:].transpose(0,2,1)@pw).astype(np.intp)
        charts=np.sort(maps[:,coords],axis=2)
        keys=sum(T[charts[:,:,j]] for j,T in enumerate(tables))
        stab=int((keys==key).sum())*prod(factorial(f) for f in Counter(extra).values())
        assert factorial(9)%stab==0
        mass+=factorial(9)//stab
        seen[keys]=True
        if open9(V[pts]): seeds.append([r,*map(int,pts)])
    assert seen.all() and mass==prod(3**(8-i)-1 for i in range(r))//prod(3**(r-i)-1 for i in range(r))
assert Counter(s[0] for s in seeds)=={3:1,4:15,5:73}
print("seed payload",pack(seeds),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=243;
int A[N][N],negv[N],col[9],used[9];
unsigned char D[19][N],P[4][7][N][N];
void direct(int i,int l,int s){
 if(i==9){D[l][s]=1;return;}
 for(int j=0;j<=2;j++,s=A[s][col[i]])direct(i+1,l+j,s);
}
void second(int i,int la,int sa,int lb,int sb){
 if(i==9){P[la][lb][sa][sb]=1;return;}
 for(int j=0;j<=2-used[i]&&lb+j<=6;j++,sb=A[sb][col[i]])second(i+1,la,sa,lb+j,sb);
}
void first(int i,int l,int s){
 if(i==9){second(0,l,s,0,0);return;}
 for(int j=0;j<=2&&l+j<=3;j++,s=A[s][col[i]]){used[i]=j;first(i+1,l+j,s);}
}
struct Config{
 int cnt=0,sz[27],parent[27],inc[27];
 vector<pair<int,int>> pairs;
 Config(int a,int b,int c){
  array<int,3> cap={a,b,c};
  vector<array<int,3>> choices;
  for(int z=0;z<=c;z++)for(int y=0;y<=b;y++)for(int x=0;x<=a;x++){
   array<int,3> v={x,y,z};choices.push_back(v);
   sz[cnt]=x+y+z;
   if(cnt){inc[cnt]=x?0:y?1:2;parent[cnt]=cnt-(x?1:y?(a+1):(a+1)*(b+1));}
   cnt++;
  }
  for(int i=0;i<cnt;i++)for(int j=0;j<cnt;j++){
   bool ok=sz[i]<=3&&sz[j]<=6;
   for(int k=0;k<3;k++)ok&=choices[i][k]+choices[j][k]<=cap[k];
   if(ok)pairs.emplace_back(i,j);
  }
 }
 int check(int x,int y=0,int z=0)const{
  int pt[]={negv[x],negv[y],negv[z]},s[27]={};
  for(int i=0;i<cnt;i++){
   if(i)s[i]=A[s[parent[i]]][pt[inc[i]]];
   if(D[15-sz[i]][s[i]])return 1;
  }
  bool has3=false;
  for(int i=0;i<cnt;i++)if(sz[i]<=3&&D[3-sz[i]][s[i]]){has3=true;break;}
  if(!has3)return 0;
  for(auto [i,j]:pairs)if(sz[j]<=3&&P[3-sz[i]][3-sz[j]][s[i]][s[j]])return 2;
  for(auto [i,j]:pairs)if(P[3-sz[i]][6-sz[j]][s[i]][s[j]])return 3;
  return 0;
 }
};
long long stats[3][5][4]={},skip[3][3]={};
int main(){
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  int x=i,y=j;for(int p=1;p<N;p*=3,x/=3,y/=3)A[i][j]+=p*((x%3+y%3)%3);
  if(!A[i][j])negv[i]=j;
 }
 Config one(1,0,0),two(2,0,0),pair11(1,1,0),triple(1,1,1),pair21(2,1,0);
 int r,id=-1;
 while(cin>>r){
  ++id;for(int &x:col)cin>>x;
  memset(D,0,sizeof D);memset(P,0,sizeof P);direct(0,0,0);first(0,0,0);
  bool ok1[N],ok2[N],ok11[N][N]={};
  auto &T=stats[r-3];auto &sk=skip[r-3];
  for(int x=0;x<N;x++){
   int a=one.check(x),b=two.check(x);++T[0][a];++T[1][b];ok1[x]=!a;ok2[x]=!b;
  }
  for(int x=0;x<N;x++)for(int y=x;y<N;y++){
   if(!ok1[x]||!ok1[y]){++sk[0];continue;}
   int a=pair11.check(x,y);++T[2][a];ok11[x][y]=!a;
  }
  for(int x=0;x<N;x++)for(int y=x;y<N;y++)if(ok11[x][y])
   for(int z=y;z<N;z++)if(ok11[x][z]&&ok11[y][z]){
    int a=triple.check(x,y,z);++T[3][a];
    if(!a)cout<<"T "<<id<<" "<<x<<" "<<y<<" "<<z<<"\n";
   }
  for(int x=0;x<N;x++)for(int y=0;y<N;y++){
   if(!ok2[x]||!ok1[y]||!ok11[min(x,y)][max(x,y)]){++sk[2];continue;}
   int a=pair21.check(x,y);++T[4][a];
   if(!a)cout<<"Z "<<id<<" "<<x<<" "<<y<<"\n";
  }
 }
 for(int d=0;d<3;d++)for(int j=0;j<5;j++){
  cerr<<d+3<<" "<<j;for(auto v:stats[d][j])cerr<<" "<<v;cerr<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory(prefix="egz12-") as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data="".join(" ".join(map(str,row))+"\n" for row in seeds)
    with (p/"out").open("w") as f:
        run=subprocess.run([p/"s"],input=data,text=True,stdout=f,stderr=subprocess.PIPE,check=True)
    print("rank, stage (1,2,11,111,21), counts [open,15,3+3,3+6] after inherited rejects:")
    print(run.stderr,flush=True)
    counts=Counter()
    examples={}
    groups={}
    with (p/"out").open() as f:
        for line in f:
            kind,*fields=line.split()
            i,*pts=map(int,fields)
            counts[kind]+=1
            if len(examples.setdefault(kind,[]))<6: examples[kind].append((i,pts))
            groups[kind,i]=groups.get((kind,i),0)+1
    print("open raw extension counts",dict(counts),"examples",examples)
    print("nonempty seed groups",sorted((kind,i,n) for (kind,i),n in groups.items()))
    if sum(counts.values())<=1200:
        print("survivor payload",base64.b85encode(zlib.compress((p/"out").read_bytes(),9)).decode())
```

```python
import itertools as it, numpy as np, shutil, tempfile, subprocess, time
from pathlib import Path
from collections import Counter

F=(1<<25)-1
lo=[sum(1<<p for p in range(25) if p%5<5-x) for x in range(5)]
def shift(w,p):
    x,y=p%5,5*(p//5)
    v=((w&lo[x])<<x)|((w&(F^lo[x]))>>(5-x))
    return ((v<<y)&F)|(v>>(25-y))
def dp(w):
    d=[1]+[0]*min(15,w.bit_count())
    for i,p in enumerate((p for p in range(25) if w>>p&1),1):
        for j in range(min(i,len(d)-1),0,-1):
            d[j]|=shift(d[j-1],p)
    return d
lines=[[sum(1<<p for p in range(25) if (a*(p%5)+b*(p//5))%5==h)
        for h in range(5)] for a,b in [(0,1)]+[(1,b) for b in range(5)]]
perm=np.array([[(a*(p%5)+b*(p//5)+u)%5+5*((c*(p%5)+d*(p//5)+v)%5)
                for p in range(25)]
               for a,b,c,d in it.product(range(5),repeat=4) if (a*d-b*c)%5
               for u,v in it.product(range(5),repeat=2)],dtype=np.uint32)
lut=np.zeros((5,32,12000),dtype=np.uint32)
for k in range(5):
    for w in range(1,32):
        b=w&-w
        lut[k,w]=lut[k,w^b]|(np.uint32(1)<<perm[:,5*k+b.bit_length()-1])
def orbit(w):
    return lut[0,w&31]|lut[1,(w>>5)&31]|lut[2,(w>>10)&31]|lut[3,(w>>15)&31]|lut[4,w>>20]
R=[[0]]+[[] for _ in range(25)]
R[25]=[F]
seen=np.zeros(1<<25,dtype=bool); seen[0]=1
for m in range(1,13):
    for w in R[m-1]:
        for p in range(25):
            z=w|1<<p
            if z!=w and not seen[z]:
                o=orbit(z)
                seen[o]=1
                R[m].append(int(o.min()))
    R[25-m]=[F^w for w in R[m]]
assert seen.sum()==1<<24
del seen
bounds={}
for m in range(1,26):
    D=[d for w in R[m] if not (len(d:=dp(w))>15 and d[15]&1)]
    if not D: continue
    L=[]
    for j in range(min(m,15)+1):
        cols=set(d[j] for d in D)
        L.append((min(w.bit_count() for w in cols),
                  min(sum(bool(w&q) for q in l) for w in cols for l in lines),
                  int(all(w&1 for w in cols)) if j%5==0 else 0))
    bounds[m]=L
    print(m,[a for a,b,z in L[:m//2+1]],[b for a,b,z in L[:m//2+1]],
          "forced0",[j for j,(a,b,z) in enumerate(L) if z],flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using A=array<int,9>;
int image[432][512],B[26][16][3],ok[26],k;
A ms{},pos{},jv{};
vector<A> good;
int tag,hit,ct[4],hist[26],leftprinted;
void patterns(int i,int rem,int sz,int pr,bool zz){
 if(i==k){
  if(rem||(!(sz>=24&&pr>=4)&&!zz))return;
  A t{};
  for(int s=0;s<k;s++)t[s]=jv[s]%3;
  good.push_back(t);return;
 }
 for(int j=0;j<=min({ms[i],15,rem});j++){
  int*b=B[ms[i]][j];
  jv[i]=j;patterns(i+1,rem-j,sz+b[0]-1,pr+b[1]-1,zz&&b[2]);
 }
}
void place(int i,int used,const vector<int>&H){
 if(i==k){
  if(tag==1){ct[0]++;return;}
  if(tag==2){ct[1]++;return;}
  for(const A&t:good){
   int x=0,y=0;
   for(int a=0;a<k;a++){x+=t[a]*(pos[a]%3);y+=t[a]*(pos[a]/3);}
   if(x%3==0&&y%3==0){ct[1]++;return;}
  }
  ct[2]++;hist[ms[0]]++;
  if(k<=5&&leftprinted<50){
   cout<<"res "<<k<<" ";for(int a=0;a<k;a++)cout<<pos[a]<<":"<<ms[a]<<" ";cout<<"\n";
   leftprinted++;
  }
  return;
 }
 int z=i+1;while(z<k&&ms[z]==ms[i])z++;
 int avail=511^used;
 for(int u=avail;u;u=(u-1)&avail){
  if(__builtin_popcount((unsigned)u)!=z-i)continue;
  bool keep=true;
  for(int h:H)if(image[h][u]<u){keep=false;break;}
  if(!keep)continue;
  int p=i;for(int a=0;a<9;a++)if(u>>a&1)pos[p++]=a;
  vector<int>sub;
  for(int h:H)if(image[h][u]==u)sub.push_back(h);
  place(z,used|u,sub);
 }
}
void sizes(int i,int rem,int upper,const vector<int>&G){
 if(i==k){
  if(rem)return;
  tag=0;good.clear();
  for(int a=0;a<k;a++)if(!ok[ms[a]])tag=1;
  if(!tag){
   patterns(0,15,0,0,true);
   sort(good.begin(),good.end());good.erase(unique(good.begin(),good.end()),good.end());
   if(!good.empty()&&good.front()==A{})tag=2;
  }
  place(0,0,G);return;
 }
 for(int m=(rem+k-i-1)/(k-i);m<=min(upper,rem-(k-i-1));m++){
  ms[i]=m;sizes(i+1,rem-m,m,G);
 }
}
int main(){
 int m,n;while(cin>>m>>n){ok[m]=1;for(int j=0;j<n;j++)
  for(int h=0;h<3;h++)cin>>B[m][j][h];}
 int g=0;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
 if((a*d-b*c)%3)for(int u=0;u<3;u++)for(int v=0;v<3;v++){
  for(int w=1;w<512;w++){
   int s=__builtin_ctz((unsigned)w),x=s%3,y=s/3;
   image[g][w]=image[g][w&(w-1)] | (1<<((a*x+b*y+u)%3+3*((c*x+d*y+v)%3)));
  }g++;
 }
 if(g!=432)return 2;
 vector<int>G(g);iota(G.begin(),G.end(),0);
 for(k=2;k<=9;k++){
  fill(ct,ct+4,0);fill(hist,hist+26,0);leftprinted=0;
  sizes(0,29,25,G);
  cout<<"support "<<k<<" : forced single / forced pattern / remaining "<<ct[0]<<" "<<ct[1]<<" "<<ct[2];
  cout<<" ; residual by max m:";for(int m=1;m<=25;m++)if(hist[m])cout<<" "<<m<<":"<<hist[m];cout<<endl;
 }
}
'''
inp="\n".join(f"{m} {len(L)} "+" ".join(str(v) for row in L for v in row) for m,L in bounds.items())
with tempfile.TemporaryDirectory() as w:
    srcpath=Path(w)/"screen.cpp"; srcpath.write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    print("compiler",cc,flush=True)
    subprocess.run([cc,"-O3","-std=c++17",str(srcpath),"-o",w+"/s"],check=True)
    subprocess.run([w+"/s"],input=inp,text=True,check=True,timeout=240)
```

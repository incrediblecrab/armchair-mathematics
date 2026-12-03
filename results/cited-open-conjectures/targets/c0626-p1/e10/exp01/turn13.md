```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Every remaining profile with a fiber of seven has another fiber of at
# least four. The four triple sums of any four distinct points are distinct
# and sum to zero. Test this necessary condition in the exact reservoir
# of sums for three terms of that other fiber.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
constexpr int Q=729,L=12;
struct Bits{uint64_t w[L]{};};
int ad[Q][Q],ng[Q],X[7]; Bits tri[Q],res9[Q],res6[Q],res12;
unsigned long long marks,card,quad,dist[730]; int ex[7];
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline int pop(Bits& b){
 for(int i=0;i<L;i++)if(b.w[i]){int k=__builtin_ctzll(b.w[i]);b.w[i]&=b.w[i]-1;return 64*i+k;}
 return -1;
}
inline int size(const Bits& b){int n=0;for(auto u:b.w)n+=__builtin_popcountll(u);return n;}
inline void meet(Bits& a,const Bits& b){for(int i=0;i<L;i++)a.w[i]&=b.w[i];}
void check(){
 ++marks;
 Bits D=res12;
 for(int i=0;i<7;i++)meet(D,res6[ng[X[i]]]);
 for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
     meet(D,res9[ad[ad[X[i]][X[j]]][X[k]]]);
 int n=size(D);++dist[n];
 if(n<4)return;
 ++card;
 int pts[Q],s=0;Bits E=D;int x;while((x=pop(E))>=0)pts[s++]=x;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
    int z=ng[ad[ad[pts[i]][pts[j]]][pts[k]]];
    if(z>pts[i] && has(D,z)){
        if(!quad)std::copy(X,X+7,ex);
        ++quad;return;
    }
 }
}
void grow(Bits A,int n,int s){
 int x;
 while((x=pop(A))>=0){
    if(n==5){
        int y=ng[ad[s][x]];
        if(y<=x||!has(A,y))continue;
        bool ok=true;
        for(int j=0;j<n;j++)if(!has(tri[ad[x][X[j]]],y)){ok=false;break;}
        if(ok){X[5]=x;X[6]=y;check();}
    }else{
        Bits B=A;for(int j=0;j<n;j++)meet(B,tri[ad[x][X[j]]]);
        if(size(B)<6-n)continue;
        X[n]=x;grow(B,n+1,ad[s][x]);
    }
 }
}
int main(){
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){int a=x,b=y,s=0;
   for(int p=1;p<Q;p*=3){s+=(a%3+b%3)%3*p;a/=3;b/=3;}ad[x][y]=s;}
 for(int x=0;x<Q;x++)ng[x]=ad[x][x];
 int e,J[Q],H[Q],K[Q],root[Q];
 while(scanf("%d",&e)==1){
    for(auto p:{J,H,K,root})for(int j=0;j<Q;j++)if(scanf("%d",p+j)!=1)return 2;
    Bits start;res12={};marks=card=quad=0;std::fill(dist,dist+730,0);
    for(int x=0;x<Q;x++){
        if(H[x])put(start,x);
        if(J[ng[x]])put(res12,x);
        tri[x]={};res9[x]={};res6[x]={};
        for(int y=0;y<Q;y++){
            int t=ad[x][y],z=ng[t];
            if(t && J[z])put(tri[x],y);
            if(H[z])put(res9[x],y);
            if(K[z])put(res6[x],y);
        }
    }
    int x;while((x=pop(start))>=0){
        if(!root[x])continue;
        X[0]=x;grow(start,1,x);
    }
    printf("extra=%d normalized-root-sevens=%llu reservoir>=4:%llu distinct-zero-quad:%llu histogram:",e,marks,card,quad);
    for(int i=0;i<Q+1;i++)if(dist[i])printf(" %d:%llu",i,dist[i]);
    if(quad){printf(" example:");for(int a:ex)printf(" %d",a);}
    puts("");fflush(stdout);
 }
}
'''
# Correct the bracket grouping of the two nested addition-table lookups.
src=src.replace("res9[ad[ad[X[i]][X[j]]][X[k]]]]","res9[ad[ad[X[i]][X[j]]][X[k]]]")
p=3**np.arange(6)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
per=np.array(list(it.permutations(range(8))),dtype=np.int16)
inputs=[]
for e in (0,4,13,41,80,121,368):
    U=V[list(p)+[0,e]]
    s=((occ@U)%3)@p
    counts=np.zeros((17,729),dtype=np.int64)
    np.add.at(counts,(occ.sum(1),s),2**(occ==1).sum(1))
    A=(U[per[:,:6]]-U[per[:,6],None,:])%3
    good=np.all(((V[e]@A+U[per[:,6]])%3)==U[per[:,7]],axis=1)
    root=np.ones(729,dtype=bool)
    for a in np.unique(A[good],axis=0):
        root &= np.arange(729)<=((V@a)%3)@p
    inputs.append(" ".join(map(str,[e,*((counts[[12,9,6]]==0).astype(int).ravel()),*root.astype(int)])))
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp";exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(inputs),text=True,check=True)
```

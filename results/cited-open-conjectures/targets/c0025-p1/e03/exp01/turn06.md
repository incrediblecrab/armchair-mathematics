```python
from itertools import combinations, product
from math import comb
from collections import Counter, deque
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from sympy import Matrix

# Joint conjugacy invariants in the two graph-related 26-dimensional modules.
# Distinct signatures certify distinct G-classes; equal signatures do not yet
# certify fusion. Search both general elements and elements in the split Sylow 2.
def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
roots=set(short)|{add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)}
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
cor=[add(e[1],e[2],-1),add(e[2],e[3],-1),*a[2:]]
iv=Matrix(cor).T.inv()
coords={r:tuple(map(int,iv*Matrix(r))) for r in short}
Id=tuple(1<<j for j in range(26))
def rt(r):
    M=list(Id)
    for i,s in enumerate(short):
        if s==sc(-1,r):
            M[i]^=sum((v%2)<<(24+j) for j,v in enumerate(coords[r][2:]))^(1<<short.index(r))
        else:
            p=sum(add(s,r,-j) in roots for j in (1,2))
            for k in (1,2):
                t=add(s,r,k)
                if t in roots and comb(p+k,k)%2: M[i]^=1<<short.index(t)
    for j,c in enumerate(cor[2:]):
        if (dot(r,c)//2)%2: M[24+j]^=1<<short.index(r)
    return tuple(M)
def image(M,x):
    y=0
    while x:
        b=x&-x; y^=M[b.bit_length()-1]; x^=b
    return y
def mul(A,B): return tuple(image(A,x) for x in B)
def batch(M,X):
    y=np.zeros_like(X)
    for k in range(0,26,8):
        t=[0]
        for c in M[k:k+8]: t += [a^c for a in t]
        y ^= np.array(t,dtype=X.dtype)[(X>>k)&255]
    return y
gen=[rt(sc(s,r)) for r in a for s in (1,-1)]
X=np.array([1<<24],dtype=np.uint32)
while True:
    Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gen]))
    if len(Y)==len(X): break
    X=Y
assert len(X)==69888
# Extend the diagram involution to all roots by Weyl conjugacy.
dual=dict(zip(a,a[::-1])); todo=list(a)
for r in todo:
    for s,t in zip(a,a[::-1]):
        def refl(x,b): return add(x,b,-(2*dot(x,b)//dot(b,b)))
        u,v=refl(r,s),refl(dual[r],t)
        if u not in dual: dual[u]=v; todo.append(u)
        assert dual[u]==v
assert len(dual)==48
pos=sorted(r for r in roots if next(x for x in r if x)>0)
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using M=array<U,26>;
M I;
U act(const M&a,U x){U z=0;while(x){z^=a[__builtin_ctz(x)];x&=x-1;}return z;}
M mul(const M&a,const M&b){M r;for(int j=0;j<26;j++)r[j]=act(a,b[j]);return r;}
int hi(U x){return 31-__builtin_clz(x);}
int put(M&b,U x){while(x){int k=hi(x);if(!b[k]){b[k]=x;return 1;}x^=b[k];}return 0;}
U pmul(U x,U y){U z=0;while(y){if(y&1)z^=x;x<<=1;y>>=1;}return z;}
U charpoly(const M&a){
 M bas{},coef{}; U pol=1;
 for(int j=0;j<26;j++){
   U v=1u<<j;
   for(int k=25;k>=0;k--)if((v>>k&1)&&bas[k])v^=bas[k];
   if(!v)continue;
   coef.fill(0);
   U u=v;
   for(int k=0;;k++){
     U x=u,c=1u<<k;
     while(x&&bas[hi(x)]){int s=hi(x);x^=bas[s];c^=coef[s];}
     if(!x){pol=pmul(pol,c);break;}
     bas[hi(x)]=x;coef[hi(x)]=c;u=act(a,u);
   }
 }
 return pol;
}
U remp(U x,U f){while(x && hi(x)>=hi(f))x^=f<<(hi(x)-hi(f));return x;}
U quot(U x,U f){U z=0;while(x && hi(x)>=hi(f)){int i=hi(x)-hi(f);z^=1u<<i;x^=f<<i;}return z;}
map<U,vector<pair<U,int>>> facts;
vector<pair<U,int>> fac(U p){
 if(facts.count(p))return facts[p];
 U x=p;vector<pair<U,int>>v;
 for(U f=3;x>1&&2*hi(f)<=hi(x);f+=2)if(!remp(x,f)){
   int n=0;while(!remp(x,f)){n++;x=quot(x,f);}v.emplace_back(f,n);
 }
 if(x>1)v.emplace_back(x,1);
 return facts[p]=v;
}
string sig(const M&a){
 U p=charpoly(a);string s=to_string(p);
 for(auto [f,n]:fac(p))if(n>1){
   M b{},k;for(int j=hi(f);j>=0;j--){b=mul(a,b);if(f>>j&1)for(int t=0;t<26;t++)b[t]^=I[t];}
   k=b;s+="/";
   for(int j=1;j<=n;j++){
     M z{};int rk=0;for(U x:k)rk+=put(z,x);
     s+=char('A'+26-rk);if(26-rk==hi(f)*n)break;
     k=mul(k,b);
   }
 }
 return s;
}
int main(){
 for(int i=0;i<26;i++)I[i]=1<<i;
 array<M,32> g,d;for(int i=0;i<32;i++)for(M*m:{&g[i],&d[i]})for(U&x:*m)cin>>x;
 vector<U>X(69888);for(auto&x:X)cin>>x;
 map<string,int> seen; mt19937 rng(76813);
 int absent=0;M A=I,B=I;
 for(int i=0;i<110000;i++){
   if(i<60000){
     if(!(i%250))A=B=I;
     for(int j=0;j<6;j++){int t=rng()%8;A=mul(g[t],A);B=mul(d[t],B);}
   }else{
     A=B=I;unsigned mask=rng()&0xffffff;
     if(i<60024)mask=1u<<(i-60000);
     for(int j=0;j<24;j++)if(mask>>j&1){A=mul(g[j+8],A);B=mul(d[j+8],B);}
   }
   string k=sig(A)+":"+sig(B);
   if(seen.count(k))continue;
   int fix=0; for(U x:X)fix+=act(A,x)==x;
   seen[k]=fix;
   if(!fix){
     M t=A;int o=1;while(t!=I&&o<256){t=mul(A,t);o++;}
     cout<<"missing signature: "<<o<<" "<<k<<" sample "<<i<<"\n";absent++;
   }
 }
 cout<<"distinct joint signatures "<<seen.size()<<"; certified distinct missing classes >= "<<absent<<"\n";
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"classes.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"classes.cpp"),"-o",str(p/"classes")],check=True)
    rr=[sc(s,r) for r in a for s in (1,-1)]+pos
    data=" ".join(str(x) for r in rr for M in (rt(r),rt(dual[r])) for x in M)
    data+=" "+" ".join(map(str,X))
    out=subprocess.run([str(p/"classes")],input=data,text=True,capture_output=True,timeout=240,check=True)
    print(out.stdout)
```

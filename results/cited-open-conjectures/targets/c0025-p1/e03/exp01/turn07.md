```python
from itertools import product, combinations
from math import comb
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from sympy import Matrix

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
gg=[rt(sc(s,r)) for r in a for s in (1,-1)]
X=np.array([1<<24],dtype=np.uint32)
while True:
    Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gg]))
    if len(Y)==len(X): break
    X=Y
assert len(X)==69888
ia=Matrix(a).T.inv()
rc={r:tuple(map(int,ia*Matrix(r))) for r in roots}
pos=sorted((r for r in roots if min(rc[r])>=0),key=lambda r:(sum(rc[r]),rc[r]))
mats=list(map(rt,pos))
weights=short+[(0,)*4]*2
pivs=[next((j,k) for j in range(26) for k in range(26)
           if add(weights[k],weights[j],-1)==r and (M[j]>>k)&1) for r,M in zip(pos,mats)]
sref=[mul(rt(r),mul(rt(sc(-1,r)),rt(r))) for r in a]

# One reduced word per Weyl element, stored as a BFS tree.
simple=[tuple(short.index(add(x,r,-(2*dot(x,r)//dot(r,r)))) for x in short) for r in a]
ws=[tuple(range(24))]; seen=set(ws); tree=[]
for i,w in enumerate(ws):
    for j,s in enumerate(simple):
        t=tuple(s[k] for k in w)
        if t not in seen:
            seen.add(t); ws.append(t); tree.append((i,j))
assert len(ws)==1152

cpp=r'''
#include <array>
#include <vector>
#include <map>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using U=uint32_t;using LL=int64_t;using M=array<U,26>;
M I,rt[24],s[4];int p[24],jv[24],kv[24],si[4];
U act(const M&a,U x){U y=0;while(x){y^=a[__builtin_ctz(x)];x&=x-1;}return y;}
M mul(const M&a,const M&b){M r;for(int j=0;j<26;j++)r[j]=act(a,b[j]);return r;}
int bit(const M&x,int j){return (x[jv[j]]>>kv[j])&1;}
struct E{M a,b;};
E prod(const E&x,const E&y){return {mul(x.a,y.a),mul(y.b,x.b)};}
M conj(const M&x,const E&g){return mul(g.a,mul(x,g.b));}
struct Node{int child[2]={-1,-1};int bit=0,leaf=-1;E flip{};bool joined=false;};
vector<Node> nodes;
struct Leaf{M x;U word;int logc;array<array<int,2>,4> next;};
vector<Leaf> leaves;
int build(int i,M x,U word,vector<E> gs){
 int n=nodes.size();nodes.emplace_back();
 if(i==24){nodes[n].leaf=leaves.size();leaves.push_back({x,word,(int)gs.size(),{}});return n;}
 int b=bit(x,i),z=-1;vector<int>bad;
 for(int k=0;k<(int)gs.size();k++){bad.push_back(bit(conj(x,gs[k]),i)!=b);if(bad.back())z=k;}
 nodes[n].bit=b;
 if(z>=0){
   E g=gs[z];nodes[n].flip=g;nodes[n].joined=true;
   for(int k=0;k<z;k++)if(bad[k])gs[k]=prod(gs[k],g);
   gs.erase(gs.begin()+z);
   int c=build(i+1,x,word,gs);nodes[n].child[0]=nodes[n].child[1]=c;
 }else{
   int c=build(i+1,x,word,gs);nodes[n].child[0]=c;
   c=build(i+1,mul(x,rt[i]),word|(1u<<i),gs);nodes[n].child[1]=c;
 }
 return n;
}
int identify(M x){
 int n=0;for(int i=0;i<24;i++){
   bool b=bit(x,i)!=nodes[n].bit;
   if(b&&nodes[n].joined)x=conj(x,nodes[n].flip);
   n=nodes[n].child[b];
 }
 int j=nodes[n].leaf;assert(x==leaves[j].x);return j;
}
vector<int>par;
int find(int x){return x==par[x]?x:par[x]=find(par[x]);}
int main(){
 for(int i=0;i<26;i++)I[i]=1<<i;
 for(int i=0;i<24;i++){cin>>jv[i]>>kv[i];for(U&v:rt[i])cin>>v;}
 for(int j=0;j<4;j++){cin>>si[j];for(U&v:s[j])cin>>v;}
 vector<E>gs;for(M&r:rt)gs.push_back({r,r});build(0,I,0,gs);
 int N=leaves.size();par.resize(N);LL sum=0;
 for(int j=0;j<N;j++){par[j]=j;sum+=1LL<<(24-leaves[j].logc);}
 assert(sum==(1<<24));cout<<"Sylow classes "<<N<<"\n";
 for(int i=0;i<N;i++)for(int j=0;j<4;j++){
   Leaf&l=leaves[i];auto&v=l.next[j];v={-1,-1};
   if(bit(l.x,si[j]))continue;
   M u=l.x;
   for(int t=0;t<2;t++){
     v[t]=identify(mul(s[j],mul(u,s[j])));par[find(i)]=find(v[t]);
     if(!t)u=mul(rt[si[j]],mul(u,rt[si[j]]));
   }
 }
 vector<pair<int,int>>tree(1152);for(int i=1;i<1152;i++)cin>>tree[i].first>>tree[i].second;
 // The count for a reduced word is the number of fixed galleries of its
 // type. Every pair of fixed chambers has a unique such minimal gallery.
 vector<LL>fixed(N,1);vector<vector<LL>>v(1152,vector<LL>(N,1));
 for(int i=1;i<1152;i++){
   auto [u,j]=tree[i];
   for(int k=0;k<N;k++){
     auto t=leaves[k].next[j];v[i][k]=t[0]<0?0:v[u][t[0]]+v[u][t[1]];
     fixed[k]+=v[i][k];
   }
 }
 map<int,LL> inU;for(int k=0;k<N;k++)inU[find(k)]+=1LL<<(24-leaves[k].logc);
 vector<U>X(69888);for(auto&x:X)cin>>x;
 const LL G=3311126603366400LL;
 LL mass=0;int nc=0;
 for(auto [k,count]:inU){
   LL numerator=fixed[k]*(1LL<<24);assert(numerator%count==0);
   LL c=numerator/count;assert(G%c==0);mass+=G/c;
   for(int t=0;t<N;t++)if(find(t)==k)assert(fixed[k]==fixed[t]);
   M m=leaves[k].x;int o=1;while(m!=I){m=mul(m,m);o*=2;}
   int f=0;for(auto x:X)f+=act(leaves[k].x,x)==x;
   if(!f){nc++;cout<<"ABSENT order "<<o<<" root-word "<<leaves[k].word<<" centralizer "<<c<<" size "<<G/c<<"\n";}
 }
 cout<<"G unipotent classes "<<inU.size()<<" absent "<<nc<<" total mass "<<mass<<"\n";
 assert(mass==(1LL<<48));
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"u.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"u.cpp"),"-o",str(p/"u")],check=True)
    data=[n for (j,k),M in zip(pivs,mats) for n in (j,k,*M)]
    data += [n for r,M in zip(a,sref) for n in (pos.index(r),*M)]
    data += [n for row in tree for n in row]+list(X)
    out=subprocess.run([str(p/"u")],input=" ".join(map(str,data)),text=True,capture_output=True,timeout=240)
    print(out.stdout,out.stderr,"exit",out.returncode)
    print("Positive-root order (simple-root coefficients):",["".join(map(str,rc[r])) for r in pos])
```

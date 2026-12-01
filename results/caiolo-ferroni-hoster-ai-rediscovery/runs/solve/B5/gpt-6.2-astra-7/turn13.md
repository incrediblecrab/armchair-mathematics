```python
# Exhaust connected simple graphs on at most eight vertices, using
# contraction of connected partitions to compute H*. The short compiled
# inner loop only enumerates graphs and computes integer coefficients;
# the root certificates below are checked with Python integers.
import networkx as nx
import subprocess, shutil, tempfile, pathlib
from math import comb
from collections import Counter

graphs=[]
for G in nx.graph_atlas_g():
    n=len(G)
    if n and nx.is_connected(G):
        mask=sum(1<<(max(i,j)*(max(i,j)-1)//2+min(i,j)) for i,j in G.edges())
        graphs.append((n,mask))
graphs.sort()
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using P=array<long long,8>;
using A=array<int,8>;
struct Part { A b; int k; };
vector<Part> parts[9];
vector<int> lookup[8];
vector<P> H;
void partition(int n,int i,A &b,int k) {
 if(i==n){if(k>1 && k<n)parts[n].push_back({b,k});return;}
 for(int j=0;j<=k;j++){
  b[j]|=1<<i;partition(n,i+1,b,k+(j==k));b[j]^=1<<i;
 }
}
A adjacency(int n,int mask) {
 A a{}; int l=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,l++)if(mask&(1<<l)){
  a[i]|=1<<j;a[j]|=1<<i;
 }
 return a;
}
int encode(int n,const A &a,const A &p) {
 int m=0,l=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,l++)m|=((a[p[j]]>>p[i])&1)<<l;
 return m;
}
int canon(const A &a) {
 A p={0,1,2,3,4,5,6,7}; int ds[8],start[9],s=0;
 for(int i=0;i<8;i++)ds[i]=__builtin_popcount(a[i]);
 sort(p.begin(),p.end(),[&](int i,int j){return ds[i]!=ds[j]?ds[i]<ds[j]:i<j;});
 for(int i=0;i<8;i++)if(i==0 || ds[p[i]]!=ds[p[i-1]])start[s++]=i;
 start[s]=8;int best=(1<<28);
 do {
  best=min(best,encode(8,a,p)); int j=s-1;
  for(;j>=0;j--)if(next_permutation(p.begin()+start[j],p.begin()+start[j+1]))break;
  if(j<0)break;
 }while(true);
 return best;
}
void eval(int n,int mask) {
 A a=adjacency(n,mask); int r=n-1; P h{};int id=H.size();
 int nb[256]={0};bool ok[256]={false};
 for(int s=1;s<(1<<n);s++)nb[s]=nb[s&(s-1)]|a[__builtin_ctz(s)];
 for(int s=1;s<(1<<n);s++){
  int v=s&-s,t;
  do{t=v;v|=nb[v]&s;}while(v!=t);ok[s]=(v==s);
 }
 if(r==0)h[0]=1;
 for(int i=0;i<r;i++)h[i]=r%2?1:-1;
 for(const auto &part:parts[n]){
  int k=part.k;const auto &b=part.b;
  bool good=true;
  for(int j=0;j<k;j++)if(!ok[b[j]]){good=false;break;}
  if(!good)continue;
  int q=0,l=0;
  for(int j=1;j<k;j++)for(int i=0;i<j;i++,l++)if(nb[b[j]]&b[i])q|=1<<l;
  int idx=lookup[k][q];assert(idx>=0);
  int d=n-k,sgn=d%2?1:-1;
  for(int i=0;i<k-1;i++)for(int u=0;u<=d;u++)h[i+u]+=sgn*H[idx][i];
 }
 H.push_back(h);
 if(n<8){
  A p={0,1,2,3,4,5,6,7};
  do{lookup[n][encode(n,a,p)]=id;}while(next_permutation(p.begin(),p.begin()+n));
 }
 if(r>=5){
  cout<<n<<" "<<mask;
  for(int j=0;j<r;j++)cout<<" "<<h[j];
  cout<<"\n";
 }
}
int main(){
 for(int n=1;n<=8;n++){
  A b{};partition(n,0,b,0);
  if(n<8)lookup[n].assign(1<<(n*(n-1)/2),-1);
 }
 int n,m;vector<int> seven;
 while(cin>>n>>m){eval(n,m);if(n==7)seven.push_back(m);}
 set<int> seen;
 for(int g:seven)for(int e=1;e<128;e++){
  int v=canon(adjacency(8,g|(e<<21)));
  if(seen.insert(v).second)eval(8,v);
 }
 assert(seen.size()==11117);
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler
with tempfile.TemporaryDirectory() as td:
    dest=str(pathlib.Path(td)/"graphscan")
    subprocess.run([compiler,"-O3","-std=c++17","-x","c++","-","-o",dest],
                   input=src,text=True,check=True)
    data=subprocess.run([dest],input="".join("%d %d\n"%pair for pair in graphs),
                        text=True,capture_output=True,check=True).stdout
counts=Counter(); mins={}
for row in data.splitlines():
    n,mask,*h=map(int,row.split()); r=n-1
    assert h==h[::-1]
    g=[]
    for i in range((r-1)//2+1):
        a=h[i]; g.append(a)
        for k in range(r-2*i): h[i+k]-=a*comb(r-1-2*i,k)
    assert not any(h) and min(g)>0
    if len(g)==3:
        a,b,c=g; D=b*b-4*a*c
    else:
        d,c,b,a=g; D=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    counts[r]+=1
    if r not in mins or D<mins[r][0]: mins[r]=(D,mask,g)
assert counts=={5:112,6:853,7:11117}
print("Exhaustive graphic ranks 5,6,7:",counts,
      "min gamma discriminants (with graph mask and gamma):",mins)
```


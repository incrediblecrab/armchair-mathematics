```python
from itertools import combinations, product
from math import comb
from collections import Counter
import os, shutil, subprocess, tempfile
import sympy as sp

# Exact realizability test for a metric subbranch: four occupied parallel
# planes at equally spaced heights 0,1,2,3, in the all-double branch.
# Horizontal spacings and both horizontal coordinates are unrestricted.
# Choose a generic tangential coordinate x, label each level in increasing
# x order, and sweep the values x_i + t*z_i from t=+infinity downwards.
# Each transverse color swaps exactly two disjoint adjacent pairs.
#
# Given heights, equality of transverse slopes is LINEAR in x. The second
# horizontal coordinate satisfies the same system. Modulo span(1,z) we
# therefore need nullity >=2. At nullity 2 the system determines the whole
# spatial configuration up to an affine transformation fixing heights.
#
# Modular row reduction below is exact for all rank decisions used here.
# Each primitive matching row has norm <=6 (two disjoint edges, coefficients
# of magnitude <=3). There are at most 8 independent rows after pinning x on
# two different levels. Comparing two slopes, even incident ones, appends a
# row of norm <=9 after removing common integer scale. Testing dependence
# of two horizontal chords appends two rows of norm sqrt(2). Hadamard bounds
# every relevant minor by max(6**9, 9*6**8, 2*6**8) < 2147483647.
# Pinning deletes columns, so cannot increase these bounds.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
using namespace std;
using I=int64_t;
const int P=2147483647;
int red(I a){a=(a&P)+(a>>31);return int(a>=P?a-P:a);}
int sub(int a,int b){return a>=b?a-b:P-(b-a);}
int mul(int a,int b){return red(I(a)*b);}
int inv(int a){
 int r=1;
 for(int k=P-2;k;k>>=1){if(k&1)r=mul(r,a);a=mul(a,a);}
 return r;
}
using Row=array<int,10>;
struct Space{int d;Row v[12];};
int Z[12],A[66],B[66],id[12][12],wt[66],p[12],sg[66],hor[66];
int nt,nh,history[34][2],answer[34][2],alen,adim;
int endpoint(int e){return (1<<A[e])|(1<<B[e]);}
int coef(const Space &s,int e,int j){
 return mul(wt[e],sub(s.v[B[e]][j],s.v[A[e]][j]));
}
bool eq(const Space &s,int e,int f){
 for(int j=0;j<s.d;j++)if(coef(s,e,j)!=coef(s,f,j))return false;
 return true;
}
bool parallel(const Space &s,int e,int f){
 int j=0;while(j<s.d && !coef(s,e,j))j++;
 if(j==s.d)return true;
 int a=coef(s,e,j),b=coef(s,f,j);
 for(int k=0;k<s.d;k++)if(mul(a,coef(s,f,k))!=mul(b,coef(s,e,k)))return false;
 return true;
}
bool check_horizontal(const Space &s){
 int n[66]={};
 for(int i=0;i<nh;i++){
  int e=hor[i]; bool zero=true;
  for(int j=0;j<s.d;j++)if(coef(s,e,j)){zero=false;break;}
  if(zero)return false;
  for(int k=0;k<i;k++){
   int f=hor[k];
   if(parallel(s,e,f)){
    if((endpoint(e)&endpoint(f))||++n[e]>1||++n[f]>1)return false;
   }
  }
 }
 if(s.d==2)for(int i=0;i<nh;i++)if(n[hor[i]]!=1)return false;
 return true;
}
bool restrict_to(const Space &s,int e,int f,Space &q){
 Row v;
 int piv=-1;
 for(int j=0;j<s.d;j++){
  v[j]=sub(coef(s,e,j),coef(s,f,j));
  if(v[j])piv=j;
 }
 if(piv<0)return false;
 int b=inv(v[piv]);q.d=s.d-1;
 for(int j=0,k=0;j<s.d;j++)if(j!=piv){
  int scale=mul(v[j],b);
  for(int i=0;i<12;i++)
   q.v[i][k]=sub(s.v[i][j],mul(scale,s.v[i][piv]));
  k++;
 }
 return true;
}
long long nodes,terminal2;
bool cutoff;
chrono::steady_clock::time_point deadline;

bool dfs(const Space &s,int depth){
 ++nodes;
 if(nodes>1800000 || (!(nodes&4095) && chrono::steady_clock::now()>deadline)){
  cutoff=true;return false;
 }
 // Hash only accelerates exact equality tests; a collision is always
 // checked in the complete coefficient space.
 int hv[12]={};
 static const int weights[10]={12347,429271,177791,741143,350381,89627,
                               753653,816049,461521,241951};
 for(int i=0;i<12;i++)for(int j=0;j<s.d;j++)
  hv[i]=red(I(hv[i])+mul(weights[j],s.v[i][j]));
 int tab[128],hash[66],mate[66];
 fill(tab,tab+128,-1);fill(mate,mate+66,-1);
 int nc=0;
 for(int u=0;u<nt;u++){
  int e=sg[u],h=mul(wt[e],sub(hv[B[e]],hv[A[e]]));
  hash[e]=h;
  unsigned pos=(uint32_t(h)*2654435761u)>>25;
  while(tab[pos]>=0){
   int f=tab[pos];
   if(hash[f]==h && eq(s,e,f)){
    if(mate[f]>=0 || (endpoint(e)&endpoint(f)))return false;
    mate[e]=f;mate[f]=e;nc++;break;
   }
   pos=(pos+1)&127;
  }
  if(tab[pos]<0)tab[pos]=e;
 }
 if(s.d==2)terminal2++;
 if(2*nc==nt){
  if(!check_horizontal(s))return false;
  adim=s.d;alen=depth;
  for(int i=0;i<depth;i++)copy(history[i],history[i]+2,answer[i]);
  return true;
 }
 if(s.d==2)return false;

 int mov[11],ed[11],k=0;
 for(int i=0;i<11;i++)if(Z[p[i]]<Z[p[i+1]]){
  mov[k]=i;ed[k++]=id[p[i]][p[i+1]];
 }
 for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){
  int i=mov[a],j=mov[b],e=ed[a],f=ed[b];
  if(j==i+1 || (mate[e]>=0 && mate[e]!=f) || (mate[f]>=0 && mate[f]!=e))continue;
  Space q;bool added=restrict_to(s,e,f,q);
  history[depth][0]=e;history[depth][1]=f;
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
  bool ok=dfs(added?q:s,depth+1);
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
  if(ok || cutoff)return ok;
 }
 return false;
}
int main(){
 int sizes[4];
 while(cin>>sizes[0]>>sizes[1]>>sizes[2]>>sizes[3]){
  int pos=0;
  for(int l=0;l<4;l++)for(int a=0;a<sizes[l];a++)Z[pos++]=l;
  nt=nh=0;int k=0;
  for(int i=0;i<12;i++)for(int j=i+1;j<12;j++,k++){
   A[k]=i;B[k]=j;id[i][j]=id[j][i]=k;
   if(Z[j]!=Z[i]){sg[nt++]=k;wt[k]=6/(Z[j]-Z[i]);}
   else{hor[nh++]=k;wt[k]=1;}
  }
  Space s{};s.d=10;k=0;
  for(int i=0;i<12;i++){
   p[i]=i;
   if(i!=0 && i!=sizes[0])s.v[i][k++]=1;
  }
  nodes=terminal2=0;cutoff=false;
  deadline=chrono::steady_clock::now()+chrono::seconds(11);
  bool ok=dfs(s,0);
  for(int l:sizes)cout<<l;
  cout<<" "<<(ok?"survivor":cutoff?"unknown":"excluded")<<" "<<nodes<<" "<<terminal2;
  if(ok){
   cout<<" "<<adim;
   for(int i=0;i<alen;i++)cout<<" "<<answer[i][0]<<","<<answer[i][1];
  }
  cout<<endl;
 }
}
'''
orders=[s for s in product(range(1,7),repeat=4)
        if sum(s)==12 and s<=s[::-1] and sum(comb(a,2) for a in s)%2==0]
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"four.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"four")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    data="".join(" ".join(map(str,s))+"\n" for s in orders)
    r=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
E=list(combinations(range(12),2))
stats=Counter()
for sizes,line in zip(orders,r.stdout.splitlines(),strict=True):
    word,status,n,t,*extra=line.split()
    assert word==''.join(map(str,sizes))
    stats[status]+=1
    print(word,status,"nodes",n,"nullity-two visits",t,flush=True)
    if status!="survivor":continue
    z=[i for i,a in enumerate(sizes) for _ in range(a)]
    forms=[]
    for a,b in E:
        v=sp.zeros(1,12)
        v[b]=1;v[a]=-1
        forms.append(v/(z[b]-z[a]) if z[b]!=z[a] else v)
    pairs=[tuple(map(int,v.split(","))) for v in extra[1:]]
    eqs=[forms[e]-forms[f] for e,f in pairs]
    eqs.extend(sp.eye(12)[i,:] for i in [0,sizes[0]])
    V=sp.Matrix.vstack(*eqs).nullspace()
    assert len(V)==int(extra[0])
    if len(V)>2:
        print("Unresolved transverse matching space, rational nullity",len(V),
              "sweep constraints",pairs,flush=True)
        continue
    pts=[sp.Matrix([V[0][i],V[1][i],z[i]]) for i in range(12)]
    def key(v):
        a=next(x for x in v if x)
        return tuple(v/a)
    D=Counter(key(pts[b]-pts[a]) for a,b in E)
    assert set(D.values())=={2} and len(D)==33
    U={key(sp.Matrix(d).cross(sp.Matrix(e))) for d,e in combinations(D,2)}
    hist=Counter(len({sp.Matrix(u).dot(p) for p in pts}) for u in U)
    print("rational sites",list(map(tuple,pts)),"generic m=12, one-color m=10;",
          "cross-product histogram",sorted(hist.items()),flush=True)
print("Equally spaced four-level height orders:",dict(stats))
```

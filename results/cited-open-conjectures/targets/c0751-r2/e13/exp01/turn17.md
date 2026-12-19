```python
from itertools import permutations
from collections import Counter
import os, shutil, subprocess, tempfile

# Test an ordinary (2,2) anchor with eight equally spaced occupied
# planes. This is not the four-level branch of turn 7. A height word
# has two a-pairs, two b-pairs and four singletons. Project along a.
# Delete the two resulting heavy sites: the eight light sites occupy
# six heights, with two b-pairs. Every nonhorizontal slope among the
# lights must occur evenly: the full transverse edge count in that
# quotient direction is LL+2*LH+4*HH. Test this over R exactly, then
# require the analogous test after exchanging a and b.
#
# For fixed rational heights every pairing of slopes imposes rational
# homogeneous LINEAR equations on the transverse coordinates y. A real
# solution keeping both b-pairs distinct implies a rational one. Pin y=0
# at two distinct heights by subtracting an affine function of height.
# Clear denominators and divide by the gcd: some free coordinate is a
# unit mod 11. Its projective mod-11 residue is among the vectors below.
# Residue collisions are only a search filter, never a real solution.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
const int P=2147483647;
int mul(int a,int b){I v=I(a)*b;v=(v&P)+(v>>31);return int(v>=P?v-P:v);}
int sub(int a,int b){return a>=b?a-b:P-(b-a);}
int inv(int a){
 int r=1;
 for(int k=P-2;k;k>>=1){if(k&1)r=mul(r,a);a=mul(a,a);}
 return r;
}
struct Space{int d;int v[8][6];};
int z[8],aa[26],bb[26],w[26],w11[26],doubles[2],freepos[6];
int res[8],bucket[26],hist[6][2],sol[6][2],sdepth,sdim;
int zs[8],nf;
long long trials,paritypass,nodes;
int cf(const Space&s,int e,int j){
 return mul(w[e],sub(s.v[bb[e]][j],s.v[aa[e]][j]));
}
bool same(const Space&s,int e,int f){
 for(int j=0;j<s.d;j++)if(cf(s,e,j)!=cf(s,f,j))return false;
 return true;
}
bool dfs(const Space&s,int depth){
 ++nodes;
 for(int i:doubles){
  bool ok=false;
  for(int j=0;j<s.d;j++)if(s.v[i][j]!=s.v[i+1][j]){ok=true;break;}
  if(!ok)return false;
 }
 // Cancel identical linear forms in pairs within each residue. An odd
 // class must coincide with another currently odd class in its bucket.
 int repr[11][26],num[11]={};
 for(int e=0;e<26;e++){
  int b=bucket[e],i=0;
  while(i<num[b] && !same(s,e,repr[b][i]))i++;
  if(i==num[b])repr[b][num[b]++]=e;
  else repr[b][i]=repr[b][--num[b]];
 }
 int b=-1;
 for(int i=0;i<11;i++)if(num[i] && (b<0||num[i]<num[b]))b=i;
 if(b<0){
  sdepth=depth;sdim=s.d;
  for(int i=0;i<depth;i++){sol[i][0]=hist[i][0];sol[i][1]=hist[i][1];}
  return true;
 }
 if(s.d==1)return false;
 int e=repr[b][0];
 for(int i=1;i<num[b];i++){
  int f=repr[b][i],v[6],piv=-1;
  for(int j=0;j<s.d;j++){v[j]=sub(cf(s,e,j),cf(s,f,j));if(v[j])piv=j;}
  if(piv<0)abort();
  Space q{};q.d=s.d-1;
  int b0=inv(v[piv]);
  for(int j=0,k=0;j<s.d;j++)if(j!=piv){
   int a=mul(v[j],b0);
   for(int l=0;l<8;l++)q.v[l][k]=sub(s.v[l][j],mul(a,s.v[l][piv]));
   k++;
  }
  hist[depth][0]=e;hist[depth][1]=f;
  if(dfs(q,depth+1))return true;
 }
 return false;
}
bool residues(int k,bool started,const Space&s){
 if(k==6){
  if(!started)return false;
  trials++;
  unsigned parity=0;
  for(int e=0;e<26;e++){
   int a=(11+res[bb[e]]-res[aa[e]])*w11[e]%11;
   bucket[e]=a;parity^=1u<<a;
  }
  if(parity)return false;
  paritypass++;return dfs(s,0);
 }
 for(int a=0;a<=(started?10:1);a++){
  res[freepos[k]]=a;
  if(residues(k+1,started||a,s))return true;
 }
 return false;
}
int main(){
 string word;
 while(cin>>word){
  int n=0,t=0;
  for(int i=0;i<8;i++){
   if(word[i]=='a')continue;
   if(word[i]=='b')doubles[t++]=n;
   z[n++]=i;
   if(word[i]=='b')z[n++]=i;
  }
  if(n!=8||t!=2)abort();
  int second=1;
  while(z[second]==z[0])second++;
  Space s{};s.d=6;int k=0;
  for(int i=0;i<8;i++){res[i]=0;if(i!=0&&i!=second){freepos[k]=i;s.v[i][k++]=1;}}
  k=0;
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(z[i]!=z[j]){
   aa[k]=i;bb[k]=j;int dz=z[j]-z[i];w[k]=inv(dz);
   for(int a=1;a<11;a++)if(a*dz%11==1)w11[k]=a;
   k++;
  }
  if(k!=26)abort();
  trials=paritypass=nodes=0;
  bool ok=residues(0,false,s);
  cout<<word<<" "<<ok<<" "<<trials<<" "<<paritypass<<" "<<nodes;
  if(ok){cout<<" "<<sdim;for(int i=0;i<sdepth;i++)cout<<" "<<sol[i][0]<<","<<sol[i][1];}
  cout<<"\n";
 }
}
'''
# Rank tests in the second prime are exact. After clearing a slope
# equality's two denominators its row norm is <=sqrt(6)*7 (even for
# incident edges); the six-column pinned matrix therefore has every
# minor <18^6<P, including when a same-height difference row is added.
words=sorted({''.join(p) for p in permutations('aabbssss')})
reps=[w for w in words if w<=w[::-1]]
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"ordinary.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"ordinary")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    text=subprocess.check_output([exe],input='\n'.join(reps)+'\n',text=True)

import sympy as sp
from itertools import combinations
def replay(w,dim,pairs):
    z=[i for i,c in enumerate(w) for _ in range({'a':0,'b':2,'s':1}[c])]
    edges=[(i,j) for i,j in combinations(range(8),2) if z[i]!=z[j]]
    forms=[]
    for i,j in edges:
        r=sp.zeros(1,8);r[i]=-1;r[j]=1
        forms.append(r/(z[j]-z[i]))
    pins=[0,next(i for i in range(8) if z[i]!=z[0])]
    R=sp.Matrix.vstack(*(list(sp.eye(8)[i,:] for i in pins)
                         +[forms[i]-forms[j] for i,j in pairs]))
    K=sp.Matrix.hstack(*R.nullspace())
    assert K.cols==dim
    assert all(k%2==0 for k in Counter(tuple(r*K) for r in forms).values())
    assert all(K[i,:]!=K[j,:] for i,j in combinations(range(8),2) if z[i]==z[j])
    return K

live={}
dims=Counter()
tot=[0]*3
example=None
for line in text.splitlines():
    w,ok,tr,pa,no,*rest=line.split()
    ok=int(ok)
    for i,v in enumerate((tr,pa,no)):tot[i]+=int(v)
    live[w]=live[w[::-1]]=bool(ok)
    if not ok:
        assert int(tr)==(11**6-1)//10
        continue
    dim=int(rest[0])
    pairs=[tuple(map(int,v.split(','))) for v in rest[1:]]
    K=replay(w,dim,pairs)
    dims[dim]+=1
    if example is None:example=(w,dim,pairs,K.tolist())
swap=str.maketrans('ab','ba')
joint=[w for w in words if live[w] and live[w.translate(swap)]]
print("Oriented pencils up to height reversal:",len(reps),
      "exactly feasible light tests",sum(dims.values()),"first witness dimensions",dict(dims))
print("Primitive mod-11 residues visited / parity passes / exact subspaces:",tot)
print("420 height words by individually feasible pencil count:",
      sorted(Counter(int(live[w])+int(live[w.translate(swap)]) for w in words).items()))
print("Joint survivors up to reversal and exchanging anchors:",
      sorted({min(w,w[::-1],w.translate(swap),w[::-1].translate(swap)) for w in joint}))
print("First replayed light-only rational kernel (not a spatial S):",example)
```

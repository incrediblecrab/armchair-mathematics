```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import reduce
from math import gcd, lcm
import os, shutil, subprocess, tempfile
import sympy as sp

# Complete the six joint survivors of the equally spaced ordinary-anchor
# test. Turn 17 stopped at the FIRST eight-light kernel in each pencil;
# here enumerate ALL kernels, then glue the two pencils on the same 12
# sites. The missing coordinate at each of the four double levels is
# free. Transverse spatial colors must pair entire (x-slope,y-slope)
# vectors, not just match the two slope histograms separately.
words = ['abssssba','asbssbsa','assbbssa','sabssbas','sasbbsas','ssabbass']
swap = str.maketrans('ab','ba')
oriented = sorted(set(words) | {w.translate(swap) for w in words})

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
using namespace std;
const int P=2147483647;
int mul(int a,int b){
 int64_t v=int64_t(a)*b;v=(v&P)+(v>>31);
 return int(v>=P?v-P:v);
}
int sub(int a,int b){return a>=b?a-b:P-(b-a);}
int inv(int a){
 int b=1;
 for(int k=P-2;k;k>>=1){if(k&1)b=mul(a,b);a=mul(a,a);}
 return b;
}
struct Space{int d,v[8][6];};
int z[8],aa[26],bb[26],w[26],w11[26],dbl[2],freepos[6],res[8],bucket[26];
set<array<int,26>> answers;
long long trials,passes,nodes;
int cf(const Space&s,int e,int j){
 return mul(w[e],sub(s.v[bb[e]][j],s.v[aa[e]][j]));
}
bool same(const Space&s,int e,int f){
 for(int j=0;j<s.d;j++)if(cf(s,e,j)!=cf(s,f,j))return false;
 return true;
}
void dfs(const Space&s){
 nodes++;
 for(int i:dbl){
  bool ok=false;
  for(int j=0;j<s.d;j++)if(s.v[i][j]!=s.v[i+1][j])ok=true;
  if(!ok)return;
 }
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
  array<int,26> key;
  for(int e=0;e<26;e++){
   int f=0;while(f<e&&!same(s,e,f))f++;
   key[e]=f;
  }
  answers.insert(key);return;
 }
 if(s.d==1)return;
 int e=repr[b][0];
 for(int i=1;i<num[b];i++){
  int f=repr[b][i],v[6],piv=-1;
  for(int j=0;j<s.d;j++){v[j]=sub(cf(s,e,j),cf(s,f,j));if(v[j])piv=j;}
  if(piv<0)abort();
  Space q{};q.d=s.d-1;int b0=inv(v[piv]);
  for(int j=0,k=0;j<s.d;j++)if(j!=piv){
   int a=mul(v[j],b0);
   for(int l=0;l<8;l++)q.v[l][k]=sub(s.v[l][j],mul(a,s.v[l][piv]));
   k++;
  }
  dfs(q);
 }
}
void residues(int k,bool started,const Space&s){
 if(k==6){
  if(!started)return;
  trials++;unsigned parity=0;
  for(int e=0;e<26;e++){
   int a=(11+res[bb[e]]-res[aa[e]])*w11[e]%11;
   bucket[e]=a;parity^=1u<<a;
  }
  if(!parity){passes++;dfs(s);}
  return;
 }
 for(int a=0;a<=(started?10:1);a++){
  res[freepos[k]]=a;residues(k+1,started||a,s);
 }
}
int main(){
 string word;
 while(cin>>word){
  int n=0,t=0;
  for(int i=0;i<8;i++){
   if(word[i]=='a')continue;
   if(word[i]=='b')dbl[t++]=n;
   z[n++]=i;if(word[i]=='b')z[n++]=i;
  }
  int second=1;while(z[second]==z[0])second++;
  Space s{};s.d=6;int k=0;
  for(int i=0;i<8;i++){
   res[i]=0;if(i!=0 && i!=second){freepos[k]=i;s.v[i][k++]=1;}
  }
  k=0;
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(z[i]!=z[j]){
   aa[k]=i;bb[k]=j;int dz=z[j]-z[i];w[k]=inv(dz);
   for(int a=1;a<11;a++)if(a*dz%11==1)w11[k]=a;
   k++;
  }
  if(k!=26||t!=2||n!=8)abort();
  trials=passes=nodes=0;answers.clear();residues(0,false,s);
  cout<<"S "<<word<<" "<<trials<<" "<<passes<<" "<<nodes<<" "<<answers.size()<<"\n";
  for(auto &key:answers){
   cout<<"K "<<word;for(int a:key)cout<<" "<<a;cout<<"\n";
  }
 }
}
'''
# A rational generic member of any real matching stratum exists, since
# the defining equations are rational linear and the exclusions are
# finitely many proper hyperplanes. Its pinned primitive integer vector
# has a nonzero residue mod 11. The second modulus gives exact ranks:
# every pinned slope-equality row has norm <18 after clearing the two
# height differences, so all minors through order 6 have size <18**6<P.
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"allkernels.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"allkernels")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    text=subprocess.check_output([exe],input="\n".join(oriented)+"\n",text=True)
keys=defaultdict(list)
for line in text.splitlines():
    tag,w,*v=line.split()
    if tag=="S":
        trials,passes,nodes,n=map(int,v)
        assert trials==(11**6-1)//10
        print(w,"residues / passes / nodes / distinct kernels",trials,passes,nodes,n)
    else:
        keys[w].append(tuple(map(int,v)))

def family(w,key):
    # This coordinate is constant on a-pairs and separates b-pairs.
    # Pin the separation of the first b-pair to 1. This normalization
    # parametrizes the whole kernel modulo independent coordinate scaling.
    z=[i for i,c in enumerate(w) for _ in range({'a':0,'b':2,'s':1}[c])]
    light=[(i,j) for i,j in combinations(range(8),2) if z[i]!=z[j]]
    forms=[]
    for i,j in light:
        r=sp.zeros(1,8);r[i]=-1;r[j]=1
        forms.append(r/(z[j]-z[i]))
    pins=[0,next(i for i in range(8) if z[i]!=z[0])]
    eq=[sp.eye(8)[i,:] for i in pins]+[forms[e]-forms[f] for e,f in enumerate(key) if e!=f]
    K=sp.Matrix.hstack(*sp.Matrix.vstack(*eq).nullspace())
    vals=[tuple(r*K) for r in forms]
    assert tuple(vals.index(v) for v in vals)==key
    assert all(n%2==0 for n in Counter(vals).values())
    doubles=[i for i in range(7) if z[i]==z[i+1]]
    assert len(doubles)==2 and all(K[i,:]!=K[i+1,:] for i in doubles)
    h=doubles[0]
    diff=K[h+1,:]-K[h,:]
    j=next(j for j in range(K.cols) if diff[j])
    const=K[:,j]/diff[j]
    F=sp.Matrix.hstack(const,*(K[:,k]-diff[k]*const for k in range(K.cols) if k!=j))
    # Rows are affine forms [constant, coefficients...]. Append two
    # further independent variables for the unknown a-level coordinates.
    full=[];u=a=0
    for c in w:
        if c=='a':
            r=[0]*K.cols+[int(a==0),int(a==1)]
            full.extend((r,r));a+=1
        else:
            for _ in range(2 if c=='b' else 1):
                full.append(list(F[u,:])+[0,0]);u+=1
    den=lcm(*(int(sp.denom(t)) for r in full for t in r))
    return K.cols,tuple(tuple(int(den*t) for t in r) for r in full)

families={}
for w in oriented:
    fs=[family(w,k) for k in keys[w]]
    families[w]=sorted(set(F for d,F in fs))
    print("Rationally replayed",w,"by pinned linear nullity",dict(Counter(d for d,F in fs)),
          "distinct normalized affine families",len(families[w]),flush=True)

def subrow(v,u):return tuple(a-b for a,b in zip(v,u))
def restrict(rows,diff):
    j=next((k for k in range(1,len(diff)) if diff[k]),None)
    if j is None:
        assert diff[0]==0
        return rows
    a=diff[j]
    out=[tuple(a*t-v[j]*s for k,(t,s) in enumerate(zip(v,diff)) if k!=j) for v in rows]
    scale=reduce(gcd,(abs(t) for v in out for t in v),0) or 1
    return tuple(tuple(t//scale for t in v) for v in out)

def search(w,X,Y):
    z=[i for i,c in enumerate(w) for _ in range(1+(c!='s'))]
    transverse=[(i,j) for i,j in combinations(range(12),2) if z[i]!=z[j]]
    hpair=[(i,j) for i,j in combinations(range(12),2) if z[i]==z[j]]
    assert len(transverse)==62 and len(hpair)==4
    V=[(1<<i)|(1<<j) for i,j in transverse]
    def make(F):
        return tuple(tuple(t*(420//(z[j]-z[i])) for t in subrow(F[j],F[i]))
                     for i,j in transverse)+F
    stats=Counter()
    witness=[]
    def visit(A,B):
        stats["nodes"]+=1
        for i,j in hpair:
            if A[62+i]==A[62+j] and B[62+i]==B[62+j]:
                stats["coincidence"]+=1;return
        g=defaultdict(list)
        for e in range(62):g[A[e],B[e]].append(e)
        if any(len(v)>2 or (len(v)==2 and V[v[0]]&V[v[1]]) for v in g.values()):
            stats["invalid forced color"]+=1;return
        un=[v[0] for v in g.values() if len(v)==1]
        if not un:
            stats["complete transverse colorings"]+=1
            if not witness:
                witness.append((A[62:],B[62:],z))
            return
        best=None
        for e in un:
            partners=[]
            for f in un:
                if V[e]&V[f]:continue
                if A[e][1:]==A[f][1:] and A[e][0]!=A[f][0]:continue
                if B[e][1:]==B[f][1:] and B[e][0]!=B[f][0]:continue
                partners.append(f)
            if not partners:
                stats["edge with no mate"]+=1;return
            if best is None or len(partners)<len(best[1]):best=(e,partners)
        e,opts=best
        for f in opts:
            visit(restrict(A,subrow(A[e],A[f])),restrict(B,subrow(B[e],B[f])))
    visit(make(X),make(Y))
    return stats,witness

def primitive(v):
    d=reduce(gcd,map(abs,v))
    assert d
    if next(t for t in v if t)<0:d=-d
    return tuple(t//d for t in v)
def cross(v,w):
    a,b,c=v;x,y,z=w
    return (b*z-c*y,c*x-a*z,a*y-b*x)

grand=Counter()
for w in words:
    st=Counter();wit=None
    for X in families[w.translate(swap)]:
        for Y in families[w]:
            s,a=search(w,X,Y)
            st.update(s);st["kernel pairs"]+=1
            if a and wit is None:wit=a[0]
    grand.update(st)
    print("Complete joint matching search",w,dict(st),flush=True)
    if wit is not None:
        A,B,z=wit
        # Select a generic rational member of this one surviving stratum.
        # An odd result here only rejects this member, not the stratum.
        for t in range(2,2002):
            def ev(v,off):
                return v[0]+sum(c*t**(off+i) for i,c in enumerate(v[1:],1))
            pts=[(ev(a,0),ev(b,len(A[0])),k) for a,b,k in zip(A,B,z)]
            if len(set(pts))!=12:continue
            D=Counter(primitive(subrow(q,p)) for p,q in combinations(pts,2))
            if len(D)!=33 or set(D.values())!={2}:continue
            U={primitive(cross(v,u)) for v,u in combinations(D,2)}
            hist=Counter(len({sum(x*y for x,y in zip(p,u)) for p in pts}) for u in U)
            print("Exact member",pts,"generic m=12, one-color m=10, cross-product counts",
                  sorted(hist.items()),"unfixed parameter counts",len(A[0])-1,len(B[0])-1)
            break
        else:
            raise RuntimeError("Surviving stratum not replayed")
print("Totals:",dict(grand))
```

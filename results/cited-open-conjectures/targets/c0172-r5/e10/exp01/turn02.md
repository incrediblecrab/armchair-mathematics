```python
from pathlib import Path
import sys, subprocess, shutil
work=Path("/tmp/joint_seam_n5g5y7nz")
sys.path.insert(0,str(work))
import seam
for k,j in [(4,1),(5,1),(6,1),(6,2)]:
    path=work/f"s{k}{j}"
    with path.open("w") as out:
        for b,n,F in seam.skeletons(k,3):
            M=list(seam.markings(k,j,b,F))
            print(n,len(F),len(M),seam.chords(k,F),file=out)
            print(*(v for f in F for v in f),file=out)
            print(*(sum(1<<h for h in m) for m in M),file=out)
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
struct Assignment {
  int rainbow=0, deficient=0;
  U core=0, tip[24]={};
};
void maximal(vector<U>& S) {
  sort(S.begin(),S.end());
  S.erase(unique(S.begin(),S.end()),S.end());
  sort(S.begin(),S.end(),[](U x,U y){
    return __builtin_popcount(x)>__builtin_popcount(y);
  });
  size_t h=0;
  for(U x:S) {
    bool dominated=false;
    for(size_t i=0;i<h;i++) if((x|S[i])==S[i]) {dominated=true;break;}
    if(!dominated) S[h++]=x;
  }
  S.resize(h);
}
int main(int argc,char** argv){
  ifstream f(argv[1]);
  string p=argv[2]; int k=p.size(),n,nf,nm,ch;
  while(f>>n>>nf>>nm>>ch) {
    vector<array<int,3>> F(nf);
    vector<int> N(n), M(nm), cover(nm);
    int a[24]={};
    for(int i=0;i<k;i++) a[i]=p[i]-'0';
    for(auto &t:F) {
      for(int &v:t) f>>v;
      for(int x:t) for(int y:t) if(x!=y) N[x]|=1<<y;
    }
    for(int i=0;i<nm;i++) {
      f>>M[i];
      for(int h=0;h<nf;h++) if((M[i]>>h)&1)
        for(int v:F[h]) cover[i]|=1<<v;
    }
    vector<Assignment> A(1<<(2*(n-k)));
    for(int q=0;q<int(A.size());q++) {
      auto &d=A[q];
      for(int v=k;v<n;v++) a[v]=(q>>(2*(v-k)))&3;
      for(int v=0;v<n;v++) {
        int mask=0;
        for(int g=N[v];g;g&=g-1) mask|=1<<a[__builtin_ctz(g)];
        if(v<k) d.core|=U(mask)<<(4*v);
        else if(__builtin_popcount(mask)<min(3,__builtin_popcount((unsigned)N[v])))
          d.deficient|=1<<v;
      }
      for(int h=0;h<nf;h++){
        auto t=F[h]; int x=a[t[0]],y=a[t[1]],z=a[t[2]];
        if(x==y||y==z||x==z) continue;
        d.rainbow|=1<<h;
        for(int v:t) if(v<k) d.tip[h]|=U(1)<<(4*v+6-x-y-z);
      }
    }
    vector<U> S; S.reserve(A.size());
    for(int i=0;i<nm;i++){
      S.clear();
      for(auto &d:A) if(!(M[i]&~d.rainbow)&&!(d.deficient&~cover[i])) {
        U row=d.core;
        for(int m=M[i];m;m&=m-1) row|=d.tip[__builtin_ctz(m)];
        S.push_back(row);
      }
      maximal(S);
      // A nibble with >=3 colors already meets any opposite demand.
      // No colors from different assignments are ever pooled.
      for(U &x:S) for(int v=0;v<k;v++)
        if(__builtin_popcount((x>>(4*v))&15)>=3) x|=U(15)<<(4*v);
      maximal(S);
      U size=S.size(); fwrite(&size,sizeof(U),1,stdout);
      fwrite(S.data(),sizeof(U),size,stdout);
    }
  }
  return !f.eof();
}
'''
(work/"tab.cc").write_text(cpp)
cc=shutil.which("g++") or shutil.which("clang++")
print("compiler",cc,flush=True)
if cc:
    subprocess.run([cc,"-std=c++17","-O3",str(work/"tab.cc"),"-o",str(work/"tab")],check=True)
joinmod=r'''
from pathlib import Path
from array import array
from collections import Counter
import subprocess
from functools import lru_cache
import seam
work=Path(__file__).parent

@lru_cache(None)
def classes(k,j):
    ans=[]
    with (work/f"s{k}{j}").open() as f:
        for line in f:
            n,nf,nm,ch=map(int,line.split())
            next(f); next(f)
            ans.extend([ch]*nm)
    return ans

def table1(k,j,p):
    result=subprocess.run([work/"tab",work/f"s{k}{j}",''.join(map(str,p))],
                          stdout=subprocess.PIPE,check=True)
    words=array('I'); words.frombytes(result.stdout)
    tabs=[]; i=0
    while i<len(words):
        t=words[i]; tabs.append(tuple(sorted(words[i+1:i+1+t])))
        i+=1+t
    assert len(tabs)==len(classes(k,j))
    return tabs

def indexed(keys):
    L={}
    for i,x in enumerate(keys): L.setdefault(x,[]).append(i)
    nb=(len(keys)+7)//8
    for x,indices in L.items():
        b=bytearray(nb)
        for i in indices: b[i//8]|=1<<(i%8)
        L[x]=int.from_bytes(b,'little')
    return L

def initial(k,j):
    C=classes(k,j); ids=indexed(C)
    legal={h:sum(I for g,I in ids.items() if not h&g) for h in ids}
    return [legal[h] for h in C]

def count(P):
    return sum(x.bit_count()*n for x,n in Counter(P).items())

def step(k,j,p,P):
    T=table1(k,j,p)
    ids=indexed(T)
    rows={r:0 for t in ids for r in t}
    for t,bits in ids.items():
        for r in t: rows[r]|=bits
    # Compute unions for two genuine joint rows at a time.
    # Position demand is 3 for all simple pairs here: endpoints have
    # distinct exterior neighbors, and two matching degree-2 internal
    # ears would repeat the extra chord across the seam.
    pairs=[(r,tuple((r>>(4*i))&15 for i in range(k))) for r in rows]
    okmask={}
    for x,a in pairs:
        ybits=0
        for y,b in pairs:
            if all((u|v).bit_count()>=3 for u,v in zip(a,b)): ybits|=rows[y]
        okmask[x]=ybits
    reject={}
    for t in ids:
        bits=0
        for x in t: bits|=okmask[x]
        reject[t]=~bits
    # Share equal residual sets rather than storing a dense pair matrix.
    memo={}
    for i,(before,t) in enumerate(zip(P,T)):
        if before:
            key=(id(before),t)
            if key not in memo: memo[key]=before & reject[t]
            P[i]=memo[key]
    return len(rows),len(ids)

def run(k,j):
    P=initial(k,j)
    # Keep old sets alive during each step to make id keys unambiguous.
    left=count(P)
    print("start",k,j,len(P),left,flush=True)
    ts=sorted(seam.traces(k),key=lambda p:(
        sum(p[i]==p[i+2] for i in range(k-2)),
        sum(p[i]==p[i+1] for i in range(k-1)), -len(set(p)), p))
    for z,p in enumerate(ts,1):
        keepalive={id(x):x for x in P}
        nr,ns=step(k,j,p,P)
        a=count(P)
        if z<=3 or a<left or z==len(ts):
            print("pass",k,j,z,''.join(map(str,p)),nr,ns,"remaining ordered:",a,flush=True)
        left=a
        if not a: break
    return P
'''
(work/"batch.py").write_text(joinmod)
if cc:
    import batch
    batch.run(4,1)
```


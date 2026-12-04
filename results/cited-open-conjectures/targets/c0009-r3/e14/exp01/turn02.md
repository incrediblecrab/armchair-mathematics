```python
from pathlib import Path
import subprocess, ctypes, time, collections
root=Path("/tmp/ramsey104_w3asdm8r")
src=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=uint32_t;
using namespace std;
static inline U bit(int i){return U(1)<<i;}
static inline U low(int j){return bit(j)-1;}
static inline int pop(U m){return __builtin_popcount(m);}
extern "C" int close104(int n,U *r,U *b,int cap){
  U mask=low(n);
  while(true){
    U nr[31]={},nb[31]={};
    for(int i=0;i<n;++i){
      if((r[i]&b[i]) || pop(b[i])>cap) return 0;
      if(pop(b[i])==cap) nr[i]|=mask&~(b[i]|bit(i));
    }
    unsigned char il[31][31]={},ir[31][31]={},ol[31][31]={},orr[31][31]={};
    // il,ir: number of *additional* red edges inward of i->j and j->i.
    for(int j=0;j<n;++j){
      int mx=0;
      for(int i=j-1;i>=0;--i){
        il[i][j]=mx;
        if(r[i]&bit(j)) mx=max(mx,1+int(ir[i][j]));
        if(i+1<j) ir[i][j]=max(int(ir[i][j-1]),(r[i]&bit(j-1))?1+int(il[i][j-1]):0);
        // ir[i][j] has to be known BEFORE using it for the next i.
        if(r[i]&bit(j)) mx=max(mx,1+int(ir[i][j]));
      }
    }
    for(int i=0;i<n;++i){
      for(int j=n-1;j>i;--j){
        if(j+1<n) ol[i][j]=max(int(ol[i][j+1]),(r[i]&bit(j+1))?1+int(orr[i][j+1]):0);
        if(i>0) orr[i][j]=max(int(orr[i-1][j]),(r[j]&bit(i-1))?1+int(ol[i-1][j]):0);
        if(max(il[i][j]+ol[i][j],ir[i][j]+orr[i][j])>=8){
          if(r[i]&bit(j)) return 0;
          nb[i]|=bit(j); nb[j]|=bit(i);
        }
        // Opposite vertices of a perimeter cannot have common blue
        // neighbors on both open arcs. Propagate its 4-negative clauses.
        U in=low(j)&~low(i+1),out=mask&~(in|bit(i)|bit(j));
        U cm=b[i]&b[j], forbidden=0;
        if(cm&in) forbidden|=out;
        if(cm&out) forbidden|=in;
        if(cm&forbidden) return 0;
        nr[i]|=forbidden&b[j]; nr[j]|=forbidden&b[i];
      }
    }
    bool more=false;
    for(int i=0;i<n;++i) {
      U m=nr[i]&~r[i];
      for(;m;m&=m-1){int j=__builtin_ctz(m); r[j]|=bit(i); more=true;}
      r[i]|=nr[i];
      if(nb[i]&~b[i]) more=true;
      b[i]|=nb[i];
    }
    if(!more) return 1;
  }
}
'''
(root/'prop.cc').write_text(src)
subprocess.run(['c++','-O3','-shared','-fPIC',str(root/'prop.cc'),'-o',str(root/'prop.so')],check=True)
mod=r'''
import ctypes,itertools
from pathlib import Path
root=Path(__file__).parent
lib=ctypes.CDLL(str(root/'prop.so'))
U=ctypes.c_uint32
lib.close104.argtypes=[ctypes.c_int,ctypes.POINTER(U),ctypes.POINTER(U),ctypes.c_int]
def close(r,b,cap):
    n=len(r); v=(U*n)(*r); w=(U*n)(*b)
    if lib.close104(n,v,w,cap): return list(v),list(w)
def add(m,i,j):
    m[i]|=1<<j; m[j]|=1<<i
def init(w,t,types=()):
    # A type is (linear gap,side); side 0 permits blue anchor-neighbors
    # only BEFORE this outsider in clockwise order from the anchor.
    d=len(w); core=list(range(d-t,d))+[-1]+list(range(d-t))
    seq=[]
    for g in range(d+2):
        seq.extend(-2-i for i,(gap,s) in enumerate(types) if gap==g)
        if g<=d: seq.append(core[g])
    h=seq.index(-1)
    circ=seq[h+1:]+seq[:h]; pos={x:i for i,x in enumerate(circ)}
    n=len(seq); r=[0]*n; b=[0]*n
    for i,j in itertools.combinations(range(n),2):
        x,y=seq[i],seq[j]
        if -1 in (x,y): add(b if max(x,y)>=0 else r,i,j)
        elif min(x,y)>=0:
            lo,hi=sorted((x,y))
            if w[lo]!='A' or w[hi]!='B': add(r,i,j)
        elif max(x,y)>=0:
            z,o=max(x,y),min(x,y)
            if (pos[z]<pos[o]) != (types[-2-o][1]==0): add(r,i,j)
    return r,b
def branches():
    for line in (root/'branches.txt').read_text().splitlines():
        a,b,t,w=line.split(); yield w,int(t)
def types1(w,t):
    d=len(w); allow=[]
    for g in range(d+2):
        if d==17 and g<=t and t==10: continue
        for s in (0,1):
            if close(*init(w,t,[(g,s)]),d): allow.append((g,s))
    return allow
'''
(root/'prop.py').write_text(mod)
import sys
sys.path.insert(0,str(root))
from prop import *
start=time.monotonic()
rows=[]; hist=collections.defaultdict(collections.Counter)
for w,t in branches():
    c=close(*init(w,t),len(w))
    allow=types1(w,t) if c else []
    rows.append((w,t,allow))
    hist[w.count('A'),w.count('B')][(bool(c),len(allow))]+=1
import json
(root/'types.json').write_text(json.dumps(rows))
for split,c in hist.items():
    print(split,"core conflicts",sum(z for (ok,k),z in c.items() if not ok),
          "distinct (number of one-outsider types : branch count)",sorted((k,z) for (ok,k),z in c.items() if ok))
print("seconds",round(time.monotonic()-start,2))
```

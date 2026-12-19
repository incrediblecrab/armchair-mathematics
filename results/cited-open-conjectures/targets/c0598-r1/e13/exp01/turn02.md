```python
from pathlib import Path
import sys, subprocess, time, json
work=Path("/home/runner/work/_temp/w/p8-joint-ozfvx2is")
sys.path.insert(0,str(work))
from joint import *
import numpy as np

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
extern "C" void pairmap(int n,const uint32_t *g,int q,const uint32_t *types,uint64_t *out){
  for(uint32_t s=63;s<(1u<<n);){
    uint32_t lo=s&-s, next=s+lo, S=s;
    s=next+(((next^s)/lo)>>2);
    vector<vector<int>> comps;
    uint32_t rem=S;
    bool ok=true;
    while(rem){
      int a=-1;
      for(uint32_t v=rem;v;v&=v-1){
        int i=__builtin_ctz(v);
        int d=__builtin_popcount(g[i]&S);
        if(d>2){ok=false;break;}
        if(d<=1)a=i;
      }
      if(!ok || a<0 || comps.size()==3){ok=false;break;}
      vector<int> seq;
      while(true){
        seq.push_back(a); rem^=1u<<a;
        auto nb=g[a]&rem;
        if(!nb)break;
        a=__builtin_ctz(nb);
      }
      comps.push_back(seq);
    }
    if(!ok)continue;
    int pos[32],k=0;
    for(uint32_t v=S;v;v&=v-1)pos[__builtin_ctz(v)]=k++;
    array<vector<int>,64> b;
    for(int i=0;i<q;i++){
      uint32_t v=types[i]&S; int u=0;
      while(v){u|=1<<pos[__builtin_ctz(v)];v&=v-1;}
      b[u].push_back(i);
    }
    int h=comps.size();
    vector<int> perm;
    for(int j=0;j<h;j++)perm.push_back(j);
    do{
      for(int slots=1;slots<8;slots++)if(__builtin_popcount(unsigned(slots))==h){
        for(int rev=0;rev<(1<<h);rev++){
          int p[8],len=0,c=0;bool repeat=false;
          for(int j=0;j<3;j++){
            if(slots>>j&1){
              auto &w=comps[perm[c]];
              if(rev>>c&1){
                if(w.size()==1){repeat=true;break;}
                for(auto it=w.rbegin();it!=w.rend();it++)p[len++]=*it;
              }else for(int u:w)p[len++]=u;
              c++;
            }
            if(j<2)p[len++]=n+j;
          }
          if(repeat)continue;
          int att[2]={},e=0;
          for(int j=1;j<8;j++){
            int a=p[j-1],z=p[j];
            if(a>z)swap(a,z);
            if(a==n)e=1;
            else if(z>=n)att[z-n]|=1<<pos[a];
          }
          uint64_t code=0;
          for(int j=0;j<8;j++)code|=uint64_t(p[j])<<(5*j);
          for(int i:b[att[0]])for(int l:b[att[1]]){
            uint64_t &v=out[(size_t(i)*q+l)*2+e];
            if(!v)v=code;
          }
        }
      }
    }while(next_permutation(perm.begin(),perm.end()));
  }
}
'''
(work/"pairs.cc").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(work/"pairs.cc"),
                "-o",str(work/"pairs.so")],check=True)
src=r'''
import ctypes as ct
import numpy as np
from pathlib import Path
from joint import *
lib=ct.CDLL(str(Path(__file__).with_name("pairs.so")))
u32=np.ctypeslib.ndpointer(dtype=np.uint32,flags="C_CONTIGUOUS")
u64=np.ctypeslib.ndpointer(dtype=np.uint64,flags="C_CONTIGUOUS")
lib.pairmap.argtypes=[ct.c_int,u32,ct.c_int,u32,u64]
lib.pairmap.restype=None

def pairdata(g,ds):
    universe=0
    for v in ds.values():
        universe |= v
    ts=list(bits(universe))
    q=len(ts)
    table=np.zeros((q,q,2),dtype=np.uint64)
    lib.pairmap(len(g),np.array(g,np.uint32),q,np.array(ts,np.uint32),table)
    assert np.array_equal(table!=0,(table!=0).transpose(1,0,2))
    return ts,table

def replaypath(g,p):
    return (len(p)==len(set(p))==8 and
            all((g[p[i]]>>p[j]&1)==int(j==i+1)
                for i in range(8) for j in range(i+1,8)))

def unpack(v):
    return tuple((int(v)>>(5*j))&31 for j in range(8))

def packed(b):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(b,axis=1,bitorder="little")]

def remap(ds,ts):
    ids={t:i for i,t in enumerate(ts)}
    return {k:sum(1<<ids[t] for t in bits(d)) for k,d in ds.items()}

def ac(dom,table):
    # A type is impossible if its pair-compatible types miss a whole demand.
    comp=packed(np.any(table==0,axis=2))
    for i in range(len(comp)):
        comp[i]|=1<<i
    ds=sorted(set(dom.values()),key=lambda x:(x.bit_count(),x))
    small=[]
    for d in ds:
        if not any((d&a)==a for a in small):
            small.append(d)
    live=(1<<len(comp))-1
    rounds=[]
    while True:
        candidates=[d&live for d in small]
        if not all(candidates):
            return False,live,rounds
        dead=sum(1<<i for i in bits(live)
                 if any(not (comp[i]&d) for d in candidates))
        if not dead:
            return True,live,rounds
        rounds.append(dead.bit_count())
        live ^= dead
'''
(work/"pairlib.py").write_text(src)
from pairlib import *
from random import Random
rng=Random(87)
for m in (23,59,1023):
    start=time.monotonic()
    g=seed(m)
    obs,ds=domains(g,ROOT)
    ts,tab=pairdata(g,ds)
    for _ in range(70):
        i,j=rng.sample(range(len(ts)),2)
        e=rng.randrange(2)
        h=append(append(g,ts[i]),ts[j]|e<<len(g))
        code=tab[i,j,e]
        if code:
            assert replaypath(h,unpack(code))
        else:
            assert path8(h) is None
    good,live,rounds=ac(remap(ds,ts),tab)
    print("mask,types,arc-consistent,live,rounds,seconds:",
          m,len(ts),good,live.bit_count(),rounds,round(time.monotonic()-start,3),flush=True)

rows={int(k):v for k,v in json.loads((work/"roots.json").read_text()).items()}
start=time.monotonic()
root_ac={}
for m,row in rows.items():
    if not row[1]:
        continue
    g=seed(m)
    _,ds=domains(g,ROOT)
    ts,tab=pairdata(g,ds)
    good,live,rounds=ac(remap(ds,ts),tab)
    root_ac[m]=(good,rounds,[ts[i] for i in bits(live)])
(work/"ac.json").write_text(json.dumps(root_ac))
print("root joint-pair exclusions:",[m for m,(good,*_) in root_ac.items() if not good])
print("root arc survivors:",sum(a[0] for a in root_ac.values()),
      "seconds:",round(time.monotonic()-start,2))
```

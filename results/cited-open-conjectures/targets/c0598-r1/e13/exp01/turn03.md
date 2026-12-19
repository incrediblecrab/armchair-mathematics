```python
import base64, zlib, tempfile, pathlib, sys, time
from collections import Counter
libsrc = r'''
import itertools as I, numpy as np, ctypes as ct, subprocess
from pathlib import Path
from pysat.solvers import Solver
from functools import lru_cache

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def seed(m):
    g=[0]*12
    ee=list(zip(range(6),range(1,7)))+[(j,7+i) for i in range(5) for j in (i,6)]
    for j,e in enumerate(I.combinations(range(7,12),2)):
        if m>>j&1: ee.append(e)
    for i,j in ee: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)

ROOT=((tuple(range(5)),6),)+tuple((tuple(j for j in range(6) if j!=i),7+i) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)

def path(g):
    def dfs(p,av):
        if len(p)==8: return p
        a=g[p[-1]]
        for j in bits(a&av):
            q=dfs(p+(j,),av&~a)
            if q: return q
    for i in range(len(g)):
        q=dfs((i,),((1<<len(g))-1)^(1<<i))
        if q: return q

cpp=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
extern "C" void scan(int n,const uint32_t*g,int f,int q,const uint32_t*t,uint64_t*out){
 for(uint32_t s=(1u<<(8-f))-1;s<(1u<<n);){
  uint32_t S=s,lo=s&-s,next=s+lo,rem=s;
  s=next+(((s^next)/lo)>>2);
  vector<vector<int>> comps;
  bool ok=true;
  while(rem){
   int a=-1;
   for(uint32_t v=rem;v;v&=v-1){
    int i=__builtin_ctz(v),d=__builtin_popcount(g[i]&S);
    if(d>2){ok=false;break;} if(d<=1)a=i;
   }
   if(!ok||a<0||int(comps.size())==f+1){ok=false;break;}
   vector<int>w;
   while(true){w.push_back(a);rem^=1u<<a;auto nb=g[a]&rem;if(!nb)break;a=__builtin_ctz(nb);}
   comps.push_back(w);
  }
  if(!ok)continue;
  int pos[32],k=0;
  for(uint32_t v=S;v;v&=v-1)pos[__builtin_ctz(v)]=k++;
  array<vector<int>,128>b;
  for(int i=0;i<q;i++){
   int u=0;
   for(uint32_t v=t[i]&S;v;v&=v-1)u|=1<<pos[__builtin_ctz(v)];
   b[u].push_back(i);
  }
  int h=comps.size();vector<int>perm;
  for(int j=0;j<h;j++)perm.push_back(j);
  do{
   for(int slots=1;slots<(1<<(f+1));slots++)if(__builtin_popcount(unsigned(slots))==h)
    for(int rev=0;rev<(1<<h);rev++){
     int p[8],len=0,c=0;bool rep=false;
     for(int j=0;j<=f;j++){
      if(slots>>j&1){
       auto&w=comps[perm[c]];
       if(rev>>c&1){
        if(w.size()==1){rep=true;break;}
        for(auto it=w.rbegin();it!=w.rend();it++)p[len++]=*it;
       }else for(int u:w)p[len++]=u;
       c++;
      }
      if(j<f)p[len++]=n+j;
     }
     if(rep)continue;
     int att[2]={},e=0;
     for(int j=1;j<8;j++){
      int a=p[j-1],z=p[j];if(a>z)swap(a,z);
      if(a==n)e=1;else if(z>=n)att[z-n]|=1<<pos[a];
     }
     uint64_t code=0;
     for(int j=0;j<8;j++)code|=uint64_t(p[j])<<(5*j);
     if(f==1){for(int i:b[att[0]])out[i]=code;}
     else for(int i:b[att[0]])for(int l:b[att[1]])out[(size_t(i)*q+l)*2+e]=code;
    }
  }while(next_permutation(perm.begin(),perm.end()));
 }
}
"""
loc=Path(__file__).parent
(loc/"scan.cc").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(loc/"scan.cc"),"-o",str(loc/"scan.so")],check=True)
so=ct.CDLL(str(loc/"scan.so"))
P=lambda dtype:np.ctypeslib.ndpointer(dtype=dtype,flags="C_CONTIGUOUS")
so.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint64)]
so.scan.restype=None
def scan(g,f,ts):
    t=np.array(ts,np.uint32)
    tab=np.zeros((len(t),) if f==1 else (len(t),len(t),2),np.uint64)
    so.scan(len(g),np.array(g,np.uint32),f,len(t),t,tab)
    return tab

def check(g,p):
    return len(p)==len(set(p))==8 and all((g[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))
def unpack(c):
    return tuple((int(c)>>(5*j))&31 for j in range(8))

def instance(g,states):
    n=len(g); nb=[x|1<<j for j,x in enumerate(g)]
    opts=[tuple(bits(x)) for x in nb]; moves={}
    for C,r in states:
        assert all(not(nb[c]>>r&1) for c in C)
        for M in I.product(*(opts[c] for c in C)):
            cov=d=0
            for v in M: cov|=nb[v]; d|=1<<v
            if not cov&0 and not nb[r]&~cov: moves.setdefault((r,d),(C,M))
    one=scan(g,1,range(1<<n))
    raw={}
    for r,d in moves:
        assert not d>>r&1
        a=((1<<n)-1)^d^(1<<r); x=a; w=[]
        while True:
            t=x|1<<r
            if not one[t]:w.append(t)
            if x==0:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(w))
    # Drop supersets only for the one-round CNF, not for branching states.
    keys=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    small=[]; asbits=[]
    for k in keys:
        d=sum(1<<t for t in raw[k])
        if not any(d&a==a for a in asbits):
            small.append(k); asbits.append(d)
    return moves,raw,small,one

def pairformula(g,raw,small):
    ts=sorted(set(t for k in small for t in raw[k]))
    tab=scan(g,2,ts); ids={t:i+1 for i,t in enumerate(ts)}
    cnf=[[ids[t] for t in raw[k]] for k in small]
    a,b=np.nonzero(np.triu(np.all(tab!=0,axis=2),1))
    bans=[[-int(i)-1,-int(j)-1] for i,j in zip(a,b)]
    return ts,tab,cnf,bans

def getcore(ds,bans,q):
    guarded=[d+[-q-i-1] for i,d in enumerate(ds)]
    with Solver(name="m22",bootstrap_with=bans+guarded) as s:
        if s.solve(assumptions=[q+i+1 for i in range(len(ds))]):return None
        a=s.get_core()
        for v in a[:]:
            if v in a:
                b=[w for w in a if w!=v]
                if not s.solve(assumptions=b):a=s.get_core()
        return sorted(x-q-1 for x in a)
'''
# Runs need not share a filesystem. Emit a portable copy of the experiment library.
work=pathlib.Path(tempfile.mkdtemp())
(work/"p8.py").write_text(libsrc)
print("LIB85",base64.b85encode(zlib.compress(libsrc.encode(),9)).decode(),flush=True)
sys.path.insert(0,str(work))
from p8 import *
from random import Random
rng=Random(87)
start=time.monotonic(); stats=Counter(); cores={}; sat=[]; stopped=None
for m in reversed(range(1024)):
    if time.monotonic()-start>235:
        stopped=m;break
    g=seed(m)
    if path(g):continue
    moves,raw,small,one=instance(g,ROOT)
    if not raw[small[0]]:
        stats["empty"]+=1;continue
    ts,tab,ds,bans=pairformula(g,raw,small)
    if m in (23,59,1023):
        for _ in range(50):
            i,j=rng.sample(range(len(ts)),2);e=rng.randrange(2)
            gg=add(add(g,ts[i]),ts[j]|e<<12)
            c=tab[i,j,e]
            assert check(gg,unpack(c)) if c else not path(gg)
        print("calibration",m,len(ts),len(ds),len(bans),flush=True)
    core=getcore(ds,bans,len(ts))
    if core is None:
        sat.append(m);stats["pairSAT"]+=1
    else:
        ks=[small[i] for i in core]
        cores[m]=[(moves[k],k[0],raw[k]) for k in ks]
        stats["pairUNSAT"]+=1;stats["core"+str(len(ks))]+=1
        if len(ks)>=3 and sum(len(v)>=3 for v in cores.values())<=3:
            print("joint core",m,cores[m],flush=True)
print("processed down to",stopped,"stats",stats,"seconds",round(time.monotonic()-start,2))
print("pair UNSAT (mask,core size)",[(m,len(v)) for m,v in cores.items()])
print("pair SAT masks",sat)
```

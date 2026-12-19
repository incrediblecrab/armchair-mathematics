```python
import ctypes as ct, itertools as it, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Precompute the adjacency patterns obtained by deleting the last one or two
# labels from an ordered P8. Table keys specify *all* old-old adjacencies.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
struct P {int a,b,e;};
using Table=unordered_map<int,vector<P>>;
Table make(int k){
 Table ans;
 array<int,8> p={0,1,2,3,4,5,6,7};
 do{
  if(p[0]>p[7])continue;
  int pos[8];for(int i=0;i<8;i++)pos[p[i]]=i;
  int m=0,v=0,a=0,b=0;
  for(int i=0;i<k;i++){
   for(int j=i+1;j<k;j++,v++)if(abs(pos[i]-pos[j])==1)m|=1<<v;
   if(abs(pos[i]-pos[k])==1)a|=1<<i;
   if(k==6&&abs(pos[i]-pos[7])==1)b|=1<<i;
  }
  ans[m].push_back({a,b,k==6&&abs(pos[6]-pos[7])==1});
 }while(next_permutation(p.begin(),p.end()));
 return ans;
}
extern "C" void scan(int n,const uint32_t*g,int k,int q,const uint32_t*t,unsigned char*out){
 static Table one=make(7),two=make(6);
 const Table&tab=k==7?one:two;
 uint32_t full=(1u<<n)-1;
 for(uint32_t S=(1u<<k)-1;S<=full;){
  uint32_t s=S,lo=S&-S,nx=S+lo;S=nx+(((S^nx)/lo)>>2);
  int ix[7],h=0,m=0,v=0;
  for(auto u=s;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=tab.find(m);if(it==tab.end())continue;
  if(k==7){
   for(auto p:it->second){
    uint32_t a=0,free=full^s;
    for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
    for(uint32_t x=free;;x=(x-1)&free){out[x|a]=1;if(!x)break;}
   }
  }else{
   array<vector<int>,64> bucket;
   for(int z=0;z<q;z++){
    int u=0;for(int i=0;i<6;i++)u|=((t[z]>>ix[i])&1)<<i;
    bucket[u].push_back(z);
   }
   for(auto p:it->second)for(int a:bucket[p.a])for(int b:bucket[p.b])
    out[size_t(a)*q+b]|=1<<p.e;
  }
 }
}
'''
tmp=tempfile.TemporaryDirectory()
w=Path(tmp.name)
(w/"p.cc").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
lib=ct.CDLL(str(w/"p.so"))
P=lambda dtype:np.ctypeslib.ndpointer(dtype=dtype,flags="C_CONTIGUOUS")
lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
lib.scan.restype=None
def scan(g,k,ts=()):
    t=np.array(ts,np.uint32)
    tab=np.zeros(1<<len(g) if k==7 else (len(t),len(t)),np.uint8)
    lib.scan(len(g),np.array(g,np.uint32),k,len(t),t,tab)
    return tab

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(it.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
ROOT=((tuple(range(5)),6),)+tuple((tuple(j for j in range(6) if j!=i),7+i) for i in range(5))
def path(g):
    def go(p,av):
        if len(p)==8:return p
        a=g[p[-1]]
        for j in bits(a&av):
            h=go(p+(j,),av&~a)
            if h:return h
    for i in range(len(g)):
        h=go((i,),((1<<len(g))-1)^(1<<i))
        if h:return h
def moves(g,states):
    nb=[x|1<<i for i,x in enumerate(g)];opt=[tuple(bits(x)) for x in nb];ob={}
    for C,r in states:
        assert all(not nb[c]>>r&1 for c in C)
        for M in it.product(*(opt[c] for c in C)):
            cov=d=0
            for j in M:cov|=nb[j];d|=1<<j
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    return ob
def domains(g,ob,one):
    # ob may be just the old-root moves that remain unfilled by the anchor.
    full=(1<<len(g))-1;ds={}
    for r,d in ob:
        assert not d>>r&1
        a=full^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not one[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        ds[r,d]=tuple(reversed(ls))
    return ds
def order(ds):
    return sorted(ds,key=lambda k:(len(ds[k]),k[0],tuple(bits(k[1]))))
def essential(ds):
    acc=[];sets=[]
    for k in order(ds):
        b=sum(1<<t for t in ds[k])
        if not any(a&b==a for a in sets):acc.append(k);sets.append(b)
    return acc

def sat2(g,ds):
    if not ds:return True
    if not all(ds.values()):return False
    keys=essential(ds)
    # First try short prefixes for cheap UNSAT; SAT is reported only at full size.
    for subset in (keys[:18],keys[:75],keys):
        ts=sorted({t for k in subset for t in ds[k]})
        ids={t:i+1 for i,t in enumerate(ts)}
        tab=scan(g,6,ts)
        aa,bb=np.nonzero(np.triu(tab==3,1))
        with Solver(name="m22",bootstrap_with=[[ids[t] for t in ds[k]] for k in subset]) as s:
            for a,b in zip(aa.tolist(),bb.tolist()):s.add_clause([-a-1,-b-1])
            if not s.solve():return False
        if len(subset)==len(keys):return True

# The 187 masks certified pair-SAT on turn 3. Work in a deterministic
# interleaving so dense and sparse seeds both get tested before the time limit.
ms=[1023,1022,1020,1007,1006,1005,1004,1001,975,973,969,968,959,943,941,937,911,909,905,895,894,892,891,883,879,878,877,876,875,873,867,863,859,858,856,851,850,847,845,843,842,841,840,835,834,831,827,815,813,811,809,803,799,795,787,786,783,781,779,777,771,639,638,635,627,623,622,619,611,607,603,602,595,594,592,591,587,586,579,576,575,571,563,543,539,531,530,527,523,515,514,513,511,510,508,503,502,495,494,493,492,489,487,486,463,461,457,456,447,439,438,399,397,393,383,382,380,379,375,374,367,366,365,364,363,361,359,358,351,347,346,344,335,333,331,330,329,328,319,311,310,271,269,267,265,255,254,247,246,244,239,238,231,228,191,183,182,175,167,166,165,127,126,123,119,118,116,111,110,107,103,100,95,91,90,79,75,74,63,55,54,47,39,38,37,31,27]
import random
rng=random.Random(822)
rng.shuffle(ms)
for m in (23,1023):
    g=seed(m);one=scan(g,7); ds=domains(g,moves(g,ROOT),one)
    ts=sorted({t for d in ds.values() for t in d})
    sample=rng.sample(ts,24);tab=scan(g,6,sample)
    for i,j in it.combinations(range(len(sample)),2):
        for e in (0,1):
            h=add(add(g,sample[i]),sample[j]|e<<12)
            assert bool(tab[i,j]>>e&1)==bool(path(h))
    assert sat2(g,ds)==(m==1023)

start=time.monotonic();records={};cnt=Counter()
for m in ms:
    if time.monotonic()-start>245:break
    g=seed(m);ob=moves(g,ROOT);ds=domains(g,ob,scan(g,7))
    k=order(ds)[0];r,d=k;C,M=ob[k];answers=[]
    for a in ds[k]:
        h=add(g,a);one=scan(h,7)
        remain={k0:v for k0,v in ob.items() if not (a>>k0[0]&1 and not a&k0[1])}
        orig=domains(h,remain,one)
        # 0 = empty conditioned old domain; 1 = pair-UNSAT after conditioning;
        # 2 = new winning-state/named-move requirements give empty domain;
        # 3 = all new domains nonempty but pair-UNSAT; 4 = child pair-SAT.
        if not all(orig.values()):v=0
        elif not sat2(h,orig):v=1
        else:
            cstate=(tuple(sorted(M)),12)
            ext=domains(h,moves(h,ROOT+(cstate,)),one)
            if not all(ext.values()):v=2
            elif not sat2(h,ext):v=3
            else:v=4
        answers.append((a,v))
    records[m]=answers
    worst=max(v for a,v in answers);cnt[worst]+=1
    if worst<=1 and cnt[0]+cnt[1]<=8:
        print("one-round higher-order closure",m,"branch",r,C,M,answers,flush=True)
    if len(records)%25==0:print("progress",len(records),sorted(cnt.items()),round(time.monotonic()-start,1),flush=True)
print("completed/class histogram:",len(records),sorted(cnt.items()))
for status in range(5):
    print("class",status,sorted(m for m,v in records.items() if max(x for _,x in v)==status))
print("one-round branch details",{m:v for m,v in records.items() if max(x for _,x in v)<=1})
tmp.cleanup()
```

```python
import ctypes as ct, itertools as it, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Try dense and sparse edge phases as model-finding heuristics. Neither failure
# is an unrestricted closure. For independent representatives, a path cut can
# be batched over all types with the same incidences on its named vertices.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
struct P{int a,b,e;};
using T=unordered_map<int,vector<P>>;
T make(int k){
 T out;array<int,8>p={0,1,2,3,4,5,6,7};
 do{
  if(p[0]>p[7])continue;int pos[8],m=0,h=0,a=0,b=0;
  for(int i=0;i<8;i++)pos[p[i]]=i;
  for(int i=0;i<k;i++){
   for(int j=i+1;j<k;j++,h++)if(abs(pos[i]-pos[j])==1)m|=1<<h;
   if(abs(pos[k]-pos[i])==1)a|=1<<i;
   if(k==6&&abs(pos[7]-pos[i])==1)b|=1<<i;
  }
  out[m].push_back({a,b,k==6&&abs(pos[6]-pos[7])==1});
 }while(next_permutation(p.begin(),p.end()));return out;
}
extern "C" void scan(int n,const uint32_t*g,int k,int q,const uint32_t*t,unsigned char*out){
 static T one=make(7),two=make(6);const T&tab=k==7?one:two;
 uint32_t full=(1u<<n)-1;
 for(uint32_t s=(1u<<k)-1;s<=full;){
  auto S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;for(auto u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=tab.find(m);if(it==tab.end())continue;
  if(k==7){
   for(auto p:it->second){
    uint32_t a=0,free=full^S;for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
    for(uint32_t x=free;;x=(x-1)&free){out[x|a]=1;if(!x)break;}
   }
  }else{
   array<vector<int>,64>B;
   for(int z=0;z<q;z++){int a=0;for(int i=0;i<6;i++)a|=((t[z]>>ix[i])&1)<<i;B[a].push_back(z);}
   for(auto p:it->second)for(int a:B[p.a])for(int b:B[p.b])out[size_t(a)*q+b]|=1<<p.e;
  }
 }
}
'''
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(it.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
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
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def build(g,ts,e):
    n=len(g)
    for i,t in enumerate(ts):g=add(g,t|((((1<<i)-1)<<n) if e else 0))
    return g
def check(g,p):
    return len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))

def instance(g):
    n=len(g);nb=[x|1<<i for i,x in enumerate(g)];opt=[tuple(bits(x)) for x in nb];ob=set()
    for C,r in ROOT:
        for M in it.product(*(opt[c] for c in C)):
            cov=d=0
            for j in M:cov|=nb[j];d|=1<<j
            if not nb[r]&~cov:ob.add((r,d))
    one=scan(g,7,())
    raw=[]
    for r,d in sorted(ob):
        a=((1<<n)-1)^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not one[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        raw.append(tuple(reversed(ls)))
    sm=[];sets=[]
    for D in sorted(set(raw),key=lambda d:(len(d),d)):
        d=sum(1<<t for t in D)
        if not any(d&a==a for a in sets):sm.append(D);sets.append(d)
    return sm,ob
def scan(g,k,ts):
    t=np.array(ts,np.uint32);tab=np.zeros(1<<len(g) if k==7 else (len(t),len(t)),np.uint8)
    lib.scan(len(g),np.array(g,np.uint32),k,len(t),t,tab)
    return tab

def fixedmode(g,sm,ob,ts,tab,e,deadline):
    ids={t:i+1 for i,t in enumerate(ts)};q=len(ts);n=len(g)
    ds=[[ids[t] for t in D] for D in sm]
    hits=[0]*(q+1)
    for i,d in enumerate(ds):
        for j in d:hits[j]|=1<<i
    cuts=[];aux={};aa,bb=np.nonzero(np.triu((tab&(1<<e))!=0,1))
    with Solver(name='g4',bootstrap_with=ds) as s:
        for i,j in zip(aa.tolist(),bb.tolist()):s.add_clause([-i-1,-j-1])
        while time.monotonic()<deadline:
            if not s.solve():return ("restricted-UNSAT",len(cuts))
            pos=[i for i in s.get_model() if 0<i<=q];todo=(1<<len(ds))-1;chosen=[]
            while todo:
                j=max(pos,key=lambda v:(hits[v]&todo).bit_count())
                assert hits[j]&todo
                chosen.append(ts[j-1]);todo&=~hits[j]
            h=build(g,chosen,e);p=path(h)
            if not p:
                assert all(any(t>>r&1 and not t&d for t in chosen) for r,d in ob)
                return ("MODEL",len(cuts),chosen)
            assert check(h,p)
            assert e==0  # clique paths use at most two representatives
            named=sum(1<<v for v in p if v<n)
            at=[chosen[v-n]&named for v in p if v>=n]
            assert len(set(at))==len(at)>=3
            last=[]
            for a in at:
                key=(named,a)
                if key not in aux:
                    v=q+1+len(aux);aux[key]=v
                    for t in ts:
                        if t&named==a:s.add_clause([-ids[t],v])
                last.append(-aux[key])
            s.add_clause(last);cuts.append((p,named,at))
    return ("budget",len(cuts))

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None
    start=time.monotonic();counts=Counter();models=[];paironly=[]
    prior={794,792,538,391,263,143,135,133,87,71,59,23,15,11,7,5}
    for m in range(1023,-1,-1):
        if time.monotonic()-start>235:break
        g=seed(m)
        if m in prior or path(g):continue
        sm,ob=instance(g)
        if not sm[0]:continue
        ts=sorted(set(t for D in sm for t in D));tab=scan(g,6,ts)
        for e in (1,0):
            res=fixedmode(g,sm,ob,ts,tab,e,time.monotonic()+3)
            counts[e,res[0]]+=1
            if res[0]=="MODEL":
                models.append((m,e,len(res[2]),res[2]))
                if len(models)<=3 or len(res[2])<min(x[2] for x in models[:-1]):
                    print("globally P8-free one-round model (mask,clique flag,count,types):",models[-1],flush=True)
            elif res[1]:
                paironly.append((m,e,res[0],res[1]))
    print("counts",counts,"minimum model",min(models,key=lambda v:v[2]) if models else None)
    print("cases reaching cuts beyond pairs",len(paironly),paironly[:20])
```


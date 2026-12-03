```python
import ctypes as ct
import itertools as I
import math
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# At a game-tree node, freeze the full set of moves lacking a named reply.
# Now branch on a smallest unmet domain WITHOUT asking for any further winning
# state. Closure of this inner tree is a genuine one-round obstruction.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;
struct Tables{
 unordered_map<int,vector<int>> pat; L low[64][64]={};
 Tables(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{
   if(p[0]>p[7])continue;int pos[8],m=0,z=0,a=0;
   for(int i=0;i<8;i++)pos[p[i]]=i;
   for(int i=0;i<7;i++){
    for(int j=i+1;j<7;j++,z++)m|=int(abs(pos[i]-pos[j])==1)<<z;
    a|=int(abs(pos[i]-pos[7])==1)<<i;
   }
   pat[m].push_back(a);
  }while(next_permutation(p.begin(),p.end()));
  for(int s=0;s<64;s++)for(int x=0;x<64;x++)low[s][s&x]|=L(1)<<x;
 }
};
extern "C" void prep(int n,const U*g,L*good,int*sum){
 static Tables T;U full=(1u<<n)-1;
 fill(good,good+(1u<<(n-6)),~L(0));
 for(U s=127;s<=full;){
  U S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;
  for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++,v++)
   if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=T.pat.find(m);if(it==T.pat.end())continue;
  for(int a:it->second){
   U req=0;
   for(int i=0;i<7;i++)if(a>>i&1)req|=1u<<ix[i];
   U free=(full^S)>>6,hi=req>>6;L mask=~T.low[S&63][req&63];
   for(U x=free;;x=(x-1)&free){good[x|hi]&=mask;if(!x)break;}
  }
 }
 for(U x=0;x<=full;x++)sum[x]=int(good[x>>6]>>(x&63)&1);
 for(int i=0;i<n;i++)for(U s=0;s<=full;s+=2u<<i)
  for(U a=s;a<s+(1u<<i);a++)sum[a+(1u<<i)]+=sum[a];
}
struct Move {
 const U*g;int n,r;U C[5],nb[32];vector<U> result;unordered_set<L> seen;
 void go(int i,U d,U cov,U code,U orig){
  if(i==5){
   L key=(L(r)<<32)|d;
   if(!(nb[r]&~cov)&&seen.insert(key).second)
    result.insert(result.end(),{U(r),d,orig,code});
   return;
  }
  for(U x=nb[C[i]];x;x&=x-1){
   U j=__builtin_ctz(x);
   go(i+1,d|(1u<<j),cov|nb[j],code|(j<<(5*i)),orig);
  }
 }
};
extern "C" const U* moves(int n,const U*g,int q,const U*states,int*sz){
 static vector<U> out;Move a;a.g=g;a.n=n;
 for(int i=0;i<n;i++)a.nb[i]=g[i]|(1u<<i);
 for(int j=0;j<q;j++){
  U code=0;
  for(int i=0;i<5;i++){a.C[i]=states[6*j+i];code|=a.C[i]<<(5*i);}
  a.r=states[6*j+5];a.go(0,0,0,0,code);
 }
 out.swap(a.result);*sz=out.size()/4;return out.data();
}
bool dfs(const U*g,int v,U av,int depth){
 if(depth==8)return true;
 for(U x=g[v]&av;x;x&=x-1)
  if(dfs(g,__builtin_ctz(x),av&~g[v],depth+1))return true;
 return false;
}
extern "C" int has(int n,const U*g){
 for(int i=0;i<n;i++)if(dfs(g,i,((1u<<n)-1)^(1u<<i),1))return 1;
 return 0;
}
'''
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=(tuple(range(5))+(6,),)+tuple(tuple(j for j in range(6) if j!=i)+(7+i,) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def dec(x):return tuple((int(x)>>(5*i))&31 for i in range(5))
def has(g):return lib.has(len(g),np.array(g,np.uint32))
def obligations(g,states):
    for st in states:
        assert all(not ((g[c]|1<<c)>>st[5]&1) for c in st[:5])
    sz=ct.c_int()
    ptr=lib.moves(len(g),np.array(g,np.uint32),len(states),np.array(states,np.uint32),ct.byref(sz))
    if not sz.value:return np.zeros((0,4),np.uint32)
    return np.ctypeslib.as_array(ptr,shape=(4*sz.value,)).reshape(-1,4).copy()
class Pool:
    def __init__(self,g):
        self.n=n=len(g);self.full=(1<<n)-1
        self.good=np.empty(1<<(n-6),np.uint64);self.z=np.empty(1<<n,np.int32)
        lib.prep(n,np.array(g,np.uint32),self.good,self.z)
        self.words=self.good.tolist()
    def all(self,r,d):
        a=self.full^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if self.words[t>>6]>>(t&63)&1:ls.append(t)
            if not x:break
            x=(x-1)&a
        return ls[::-1]
    def pick(self,ob):
        r,d=ob[:,0],ob[:,1];a=self.full^d
        counts=self.z[a]-self.z[a^(1<<r)]
        idx=np.flatnonzero(counts==counts.min())
        i=min(idx,key=lambda j:(int(r[j]),tuple(bits(int(d[j])))))
        rr,dd=map(int,ob[i,:2]);D=self.all(rr,dd)
        assert len(D)==counts[i]
        return int(i),D
def remaining(ob,t):
    return ob[(((t>>ob[:,0])&1)==0)|((ob[:,1]&t)!=0)]

def static(g,ob,p,left,cap,clock):
    if not len(ob) or time.monotonic()>clock:return None
    i,D=p.pick(ob);r,d=map(int,ob[i,:2])
    if not D:return (r,d,[])
    if not left or len(D)>cap or len(g)>=18:return None
    kids=[]
    for t in D:
        sub=remaining(ob,t)
        if not len(sub):return None
        h=add(g,t);z=static(h,sub,Pool(h),left-1,cap,clock)
        if z is None:return None
        kids.append((t,z))
    return (r,d,kids)
def depth(z):
    return 0 if not z[2] else 1+max(depth(j) for t,j in z[2])
def leaves(z):
    return sum(leaves(j) for t,j in z[2]) if z[2] else 1

# Test if all paths involving at most TWO fresh vertices can be avoided
# simultaneously. A concrete hitting set and an admissible bit per pair
# certify YES. UNKNOWN is not a closure. Learn both-edge conflicts lazily.
def pairtest(g,ob,p,sec):
    deadline=time.monotonic()+sec
    raw=[p.all(int(r),int(d)) for r,d in ob[:,:2]]
    groups=sorted(set(map(tuple,raw)),key=lambda a:(len(a),a))
    ds=[];arr=[]
    for D in groups:
        a=sum(1<<t for t in D)
        if not any(a&b==b for b in arr):ds.append(D);arr.append(a)
    ts=sorted({t for D in ds for t in D});ids={t:i+1 for i,t in enumerate(ts)}
    cnf=[[ids[t] for t in D] for D in ds];hit=[0]*(1+len(ts))
    for j,d in enumerate(cnf):
        for v in d:hit[v]|=1<<j
    cache={};badpairs=[]
    with Solver(name='m22',bootstrap_with=cnf) as s:
        while time.monotonic()<deadline:
            if not s.solve():return "NO",len(badpairs),[]
            todo=(1<<len(ds))-1;chosen=[];bad=set()
            while todo:
                ranked=sorted((v for v in range(1,len(hit)) if v not in bad and hit[v]&todo),
                              key=lambda v:-(hit[v]&todo).bit_count())
                for v in ranked:
                    if s.solve(assumptions=chosen+[v]):break
                    bad.add(v)
                else:raise AssertionError
                chosen.append(v);todo&=~hit[v]
            failed=False
            for i,j in I.combinations(sorted(chosen),2):
                k=i,j
                if k not in cache:
                    h=add(g,ts[i-1]);t=ts[j-1]
                    cache[k]=next((e for e in (0,1) if not has(add(h,t|e<<len(g)))),-1)
                if cache[k]<0:
                    s.add_clause([-i,-j]);badpairs.append(k);failed=True
            if not failed:
                A=[ts[v-1] for v in sorted(chosen)]
                assert all(any(t>>int(r)&1 and not t&int(d) for t in A) for r,d in ob[:,:2])
                return "YES",len(badpairs),A
    return "UNKNOWN",len(badpairs),[]

def explore(m,g,states,trail,level):
    if time.monotonic()>end or time.monotonic()>maskend:return
    ob=obligations(g,states)
    if not len(ob):return
    p=Pool(g);i,D=p.pick(ob);stats[level,"nodes"]+=1
    if not D:
        stats[level,"empty"]+=1;return
    # Dense branches with dozens of types are not declared closed.
    if len(D)<=4:
        z=static(g,ob,p,min(4,18-len(g)),4,min(maskend,time.monotonic()+0.55))
        if z is not None:
            dep=depth(z);stats[level,"frozen"+str(dep)]+=1
            if dep>=2:
                ans,conf,A=pairtest(g,ob,p,min(3,max(0,maskend-time.monotonic())))
                stats[level,"pairs-"+ans]+=1
                if ans=="YES" or (ans=="UNKNOWN" and not samples):
                    print("frontier",m,trail,"frozen obstruction",z,
                          "pair relaxation",ans,conf,A,flush=True)
                    samples.append((m,ans))
            return
    if level>=3:return
    r,d,cc,mm=map(int,ob[i]);C,M=dec(cc),dec(mm)
    for t in D:
        if time.monotonic()>maskend:return
        h=add(g,t);assert not has(h)
        explore(m,h,states+(tuple(sorted(M))+(len(g),),),trail+[(r,C,M,t)],level+1)

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.prep.argtypes=[ct.c_int,P(np.uint32),P(np.uint64),P(np.int32)];lib.prep.restype=None
    lib.moves.argtypes=[ct.c_int,P(np.uint32),ct.c_int,P(np.uint32),ct.POINTER(ct.c_int)]
    lib.moves.restype=ct.POINTER(ct.c_uint32);lib.has.argtypes=[ct.c_int,P(np.uint32)]
    for m in (23,59,1023):
        g=seed(m);p=Pool(g);ob=obligations(g,ROOT)
        for t in range(0,4096,31):
            assert bool(p.words[t>>6]>>(t&63)&1)==(not has(add(g,t)))
        print("calibrate",m,len(ob),p.pick(ob)[1],flush=True)
    import random
    ms=list(range(1024));random.Random(818).shuffle(ms)
    priority=[1023,1022,31,27,943,95,959,255,1007,38,127,639,895,1020]
    ms=priority+[m for m in ms if m not in priority]
    skip={794,792,538,391,263,143,135,133,87,71,59,23,15,11,7,5}
    stats=Counter();samples=[];done=[]
    start=time.monotonic();end=start+247
    for m in ms:
        if time.monotonic()>end:break
        g=seed(m)
        if m in skip or has(g):continue
        maskend=min(end,time.monotonic()+4.5)
        explore(m,g,ROOT,[],0);done.append(m)
    print("seeds visited",len(done),"including seeds that failed a single domain")
    print("node statistics",sorted(stats.items()))
    print("positive samples",samples,"seconds",round(time.monotonic()-start,1))
```

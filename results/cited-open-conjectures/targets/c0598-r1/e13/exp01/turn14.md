```python
import ctypes as ct
import hashlib
import itertools as I
import math
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Census at the root: use mixed representative edges and keep every demand.
# The path separator accepts a model only after a global induced-path search.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;using W=__uint128_t;using B=unsigned char;
struct Pat{int a,b,c,e;};
struct Tables{
 unordered_map<int,vector<Pat>> db[3];
 Tables(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{
   if(p[0]>p[7])continue;int pos[8];
   for(int i=0;i<8;i++)pos[p[i]]=i;
   auto adj=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
   for(int k=5;k<=7;k++){
    int m=0,z=0,A[3]={},e=0;
    for(int i=0;i<k;i++){
     for(int j=i+1;j<k;j++,z++)m|=int(adj(i,j))<<z;
     for(int j=k;j<8;j++)A[j-k]|=int(adj(i,j))<<i;
    }
    z=0;for(int i=k;i<8;i++)for(int j=i+1;j<8;j++,z++)e|=int(adj(i,j))<<z;
    db[k-5][m].push_back({A[0],A[1],A[2],e});
   }
  }while(next_permutation(p.begin(),p.end()));
 }
};
extern "C" void scan(int n,const U*g,int k,int q,const U*t,B*out){
 static Tables T;auto&db=T.db[k-5];U full=(1u<<n)-1;
 for(U s=(1u<<k)-1;s<=full;){
  auto S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;
  for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=db.find(m);if(it==db.end())continue;
  if(k==7){
   for(auto p:it->second){
    U a=0,free=full^S;for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
    for(U x=free;;x=(x-1)&free){out[x|a]=1;if(!x)break;}
   }
  }else{
   array<vector<int>,64> b;
   for(int j=0;j<q;j++){
    int a=0;for(int i=0;i<k;i++)a|=((t[j]>>ix[i])&1)<<i;
    b[a].push_back(j);
   }
   for(auto p:it->second){
    if(k==6)for(int i:b[p.a])for(int j:b[p.b])out[size_t(i)*q+j]|=1<<p.e;
    else if(!b[p.c].empty())
     for(int i:b[p.a])for(int j:b[p.b])if(i<j){
      B *dst=out+(size_t(i)*q+j)*q;
      for(int l:b[p.c])if(j<l)dst[l]|=1<<p.e;
     }
   }
  }
 }
}
int low(W x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
bool dfs(const W*g,int v,W av,int d,int*p){
 p[d]=v;if(d==7)return true;
 for(W x=g[v]&av;x;x&=x-1)if(dfs(g,low(x),av&~g[v],d+1,p))return true;
 return false;
}
extern "C" int path(int n,const L*lo,const L*hi,int*p){
 W g[128],full=(W(1)<<n)-1;
 for(int i=0;i<n;i++)g[i]=lo[i]|(W(hi[i])<<64);
 for(int i=0;i<n;i++)if(dfs(g,i,full^(W(1)<<i),0,p))return 1;
 return 0;
}
'''
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def seed(m):
    g=[0]*12
    ee=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    ee += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in ee:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def path(g):
    n=len(g);assert n<128
    U=ct.c_uint64;p=(ct.c_int*8)()
    return tuple(p) if lib.path(n,(U*n)(*(x&((1<<64)-1) for x in g)),
                               (U*n)(*(x>>64 for x in g)),p) else None
def check(g,p):
    return len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def scan(g,k,ts=()):
    t=np.array(ts,np.uint32);q=len(t)
    sh=(1<<len(g),) if k==7 else (q,)*(8-k)
    a=np.zeros(sh,np.uint8);lib.scan(len(g),np.array(g,np.uint32),k,q,t,a)
    return a
def instance(g):
    nb=[x|1<<j for j,x in enumerate(g)]
    ob=set()
    for C,r in ROOT:
        for M in I.product(*(tuple(bits(nb[c])) for c in C)):
            cov=d=0
            for v in M:cov|=nb[v];d|=1<<v
            if not nb[r]&~cov:ob.add((r,d))
    bad=scan(g,7).tolist();full=(1<<len(g))-1;raw={}
    for r,d in ob:
        a=full^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not bad[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(ls))
    ds=[];arr=[]
    for k in sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1])))):
        a=sum(1<<t for t in raw[k])
        if not any(a&b==b for b in arr):ds.append(raw[k]);arr.append(a)
    return ob,ds

def fixedpoint(g):
    # Exact asynchronous deletion schedule. Start with S0 on every row.
    # An empty successor deletes *every* survivor of its predecessor. Empty
    # row sets are represented symbolically as symmetrized Cartesian products
    # of five balls, so this also handles 100+ vertices without n^5 storage.
    n=len(g);allv=(1<<n)-1;nb=[a|1<<v for v,a in enumerate(g)]
    init=sum(math.comb(n-b.bit_count()+4,5) for b in nb)
    def extend(cov,left,ds):
        if cov==allv:return ds
        if not left:return None
        r=min(bits(allv^cov),key=lambda j:nb[j].bit_count())
        seen=[]
        for j in sorted(bits(nb[r]),key=lambda v:-(nb[v]&~cov).bit_count()):
            a=cov|nb[j]
            if any(not a&~b for b in seen):continue
            seen.append(a)
            sol=extend(a,left-1,ds+(j,))
            if sol is not None:return sol
    D=extend(0,5,())
    if D is None:return ("pending",n,init)
    D=D+(D[0],)*(5-len(D));balls=[1<<v for v in D]
    cov=0
    for v in D:cov|=nb[v]
    assert cov==allv
    waves=0
    while not all(b==allv for b in balls):
        larger=[]
        for b in balls:
            c=0
            for v in bits(b):c|=nb[v]
            assert c&b==b and (b==allv or c!=b)
            larger.append(c)
        balls=larger;waves+=1
    # Every cop multiset now has a move chain to a previously empty row.
    # All rows are empty, and a further simultaneous update is identically 0.
    return ("empty",n,init,0,tuple(sorted(D)),waves)

def find(g,budget):
    ob,ds=instance(g)
    if not ds[0]:return "single",None
    ts=sorted(set(t for D in ds for t in D));q=len(ts);ids={t:i for i,t in enumerate(ts)}
    cnf=[[ids[t]+1 for t in D] for D in ds]
    p2=scan(g,6,ts);aa,bb=np.nonzero(np.triu(p2==3,1))
    hits=[0]*q
    for i,d in enumerate(cnf):
        for v in d:hits[v-1]|=1<<i
    attempts=0;deadline=time.monotonic()+budget;known=set()
    with Solver(name='m22',bootstrap_with=cnf) as hit:
        for i,j in zip(aa.tolist(),bb.tolist()):hit.add_clause([-i-1,-j-1])
        if not hit.solve():return "pair",None
        while time.monotonic()<deadline:
            if not hit.solve():return "needs UNSAT replay",attempts
            sel=[];bad=set();todo=(1<<len(ds))-1
            while todo:
                ranked=sorted((z for z in range(q) if z not in bad and hits[z]&todo),
                              key=lambda z:-(hits[z]&todo).bit_count())
                for z in ranked:
                    if hit.solve(assumptions=[j+1 for j in sel]+[z+1]):break
                    bad.add(z)
                else:raise AssertionError
                sel.append(z);todo&=~hits[z]
            sel.sort();w=len(sel)
            assert w+len(g)<128
            A=[ts[i] for i in sel];attempts+=1
            ev={p:i+1 for i,p in enumerate(I.combinations(range(w),2))}
            guards=[len(ev)+i+1 for i in range(w)]
            with Solver(name='m22') as s:
                for (i,j),v in ev.items():
                    a=int(p2[sel[i],sel[j]]);assert a!=3
                    if a:s.add_clause([-guards[i],-guards[j],v if a==1 else -v])
                # Separate lazily but batch *all* three-type settings when a
                # three-type path is first encountered in an edge assignment.
                triples_done=False
                while s.solve(assumptions=guards):
                    on={v for v in s.get_model() if v>0}
                    h=g;n=len(g)
                    for i,t in enumerate(A):
                        h=add(h,t|sum(1<<(n+j) for j in range(i) if ev[j,i] in on))
                    p=path(h)
                    if p is None:
                        assert all(any(t>>r&1 and not t&d for t in A) for r,d in ob)
                        assert all(h[v]&((1<<n)-1)==g[v] for v in range(n))
                        assert all(h[v] and not (h[v]>>v&1) and
                                   all(h[j]>>v&1 for j in bits(h[v])) for v in range(len(h)))
                        return "model",(h,len(ob),attempts)
                    assert check(h,p)
                    ii=tuple(sorted(v-n for v in p if v>=n));assert len(ii)>=3
                    if len(ii)==3 and not triples_done:
                        triple=scan(g,5,A)
                        a,b,c=np.nonzero(triple)
                        for i,j,k in zip(a.tolist(),b.tolist(),c.tolist()):
                            gg=[-guards[i],-guards[j],-guards[k]]
                            ee=(ev[i,j],ev[i,k],ev[j,k])
                            for e in bits(int(triple[i,j,k])):
                                s.add_clause(gg+[-v if e>>l&1 else v for l,v in enumerate(ee)])
                        triples_done=True
                    else:
                        s.add_clause([-guards[j] for j in ii]+[
                            -ev[k] if ev[k] in on else ev[k] for k in I.combinations(ii,2)])
                    if time.monotonic()>=deadline:return "budget",attempts
                core=s.get_core()
                for v in core[:]:
                    if v in core and not s.solve(assumptions=[a for a in core if a!=v]):
                        core=s.get_core()
                ix=tuple(sorted(sel[guards.index(v)] for v in core))
                assert len(ix)>=3 and ix not in known
                known.add(ix);hit.add_clause([-i-1 for i in ix])
    return "budget",attempts

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None;U=ct.POINTER(ct.c_uint64)
    lib.path.argtypes=[ct.c_int,U,U,ct.POINTER(ct.c_int)]
    stats=Counter();answers={};pending=[];audit=hashlib.sha256();start=time.monotonic()
    prior=[959,511,165,75,975,267,1023,1022]
    for m in prior+[v for v in range(1024) if v not in prior]:
        if time.monotonic()-start>246:break
        g=seed(m)
        if path(g):continue
        status,ans=find(g,2.1 if m in prior else 0.98)
        stats[status]+=1
        if status=="model":
            h,demands,tries=ans
            fp=fixedpoint(h);answers[m]=(len(h),demands,tries,fp)
            audit.update(repr((m,h,fp)).encode())
            if len(answers)<=8 or fp[0]!="empty":
                print("model/fixed point",m,answers[m],flush=True)
            if fp[0]!="empty":print("model requiring full solver",m,h,flush=True)
        elif status not in ("single","pair"):pending.append(m)
    print("counts",stats,"highest numeric mask processed",m,"seconds",round(time.monotonic()-start,1))
    print("one-round SAT masks",sorted(answers))
    print("no one-round verdict",pending)
    print("orders",sorted(Counter(v[0] for v in answers.values()).items()),
          "fixed points",Counter(v[3][0] for v in answers.values()),"audit",audit.hexdigest())
```

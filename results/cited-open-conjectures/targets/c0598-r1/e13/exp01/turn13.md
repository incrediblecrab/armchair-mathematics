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

# Sweep the entire pair-SAT frontier, not just mask 267. Test whether any
# three short demands are themselves inconsistent, allowing shared witnesses
# and all eight edge settings. A negative screen never closes a node.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;using B=unsigned char;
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
    if(k==6){
     for(int i:b[p.a])for(int j:b[p.b])out[size_t(i)*q+j]|=1<<p.e;
    }else{
     if(b[p.c].empty())continue;
     for(int i:b[p.a])for(int j:b[p.b])if(i<j){
      B *dst=out+(size_t(i)*q+j)*q;
      for(int l:b[p.c])if(j<l)dst[l]|=1<<p.e;
     }
    }
   }
  }
 }
}
extern "C" void compat(int q,const B*pair,const B*tri,L*out){
 for(int i=0;i<q;i++)for(int j=i;j<q;j++){
  if(i!=j && pair[i*q+j]==3)continue;
  for(int k=j;k<q;k++){
   bool ok=(i==j || j==k)?(i==k || pair[i*q+k]!=3):false;
   if(i<j&&j<k)
    for(int e=0;e<8;e++)if(!(tri[(i*q+j)*q+k]>>e&1)
      && !(pair[i*q+j]>>(e&1)&1) && !(pair[i*q+k]>>(e>>1&1)&1)
      && !(pair[j*q+k]>>(e>>2)&1)){ok=true;break;}
   if(ok){
    out[i*q+j]|=L(1)<<k;out[i*q+k]|=L(1)<<j;out[j*q+k]|=L(1)<<i;
    out[j*q+i]|=L(1)<<k;out[k*q+i]|=L(1)<<j;out[k*q+j]|=L(1)<<i;
   }
  }
 }
}
struct M{
 int r;U C[5],nb[32];vector<U> result;unordered_set<L> seen;
 void go(int i,U d,U cov,U code,U orig){
  if(i==5){
   if(!(nb[r]&~cov)&&seen.insert((L(r)<<32)|d).second)result.insert(result.end(),{U(r),d,orig,code});
   return;
  }
  for(U x=nb[C[i]];x;x&=x-1){
   U j=__builtin_ctz(x);go(i+1,d|(1u<<j),cov|nb[j],code|(j<<(5*i)),orig);
  }
 }
};
extern "C" const U* moves(int n,const U*g,int q,const U*states,int*sz){
 static vector<U> out;M a;
 for(int i=0;i<n;i++)a.nb[i]=g[i]|(1u<<i);
 for(int j=0;j<q;j++){
  U code=0;for(int i=0;i<5;i++){a.C[i]=states[6*j+i];code|=a.C[i]<<(5*i);}
  a.r=states[6*j+5];a.go(0,0,0,0,code);
 }
 out.swap(a.result);*sz=out.size()/4;return out.data();
}
bool dfs(const U*g,int v,U av,int d,int*p){
 p[d]=v;if(d==7)return true;
 for(U x=g[v]&av;x;x&=x-1)if(dfs(g,__builtin_ctz(x),av&~g[v],d+1,p))return true;
 return false;
}
extern "C" int path(int n,const U*g,int*p){
 for(int i=0;i<n;i++)if(dfs(g,i,((1u<<n)-1)^(1u<<i),0,p))return 1;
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
ROOT=(tuple(range(5))+(6,),)+tuple(tuple(j for j in range(6) if j!=i)+(7+i,) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def dec(x):return tuple((int(x)>>(5*i))&31 for i in range(5))
def path(g):
    p=(ct.c_int*8)()
    return tuple(p) if lib.path(len(g),(ct.c_uint32*len(g))(*g),p) else None
def check(g,p):
    return len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def scan(g,k,ts=()):
    t=np.array(ts,np.uint32);q=len(t)
    sh=(1<<len(g),) if k==7 else (q,)*(8-k)
    a=np.zeros(sh,np.uint8)
    lib.scan(len(g),np.array(g,np.uint32),k,q,t,a)
    return a
def direct(g,r,d):
    f=((1<<len(g))-1)^d^(1<<r);x=f;D=[]
    while True:
        t=x|1<<r;h=add(g,t);p=path(h)
        if p:assert check(h,p)
        else:D.append(t)
        if not x:return tuple(reversed(D))
        x=(x-1)&f

class Node:
    def __init__(self,g,st):
        self.g,self.st=g,st;n=len(g)
        sz=ct.c_int()
        p=lib.moves(n,np.array(g,np.uint32),len(st),np.array(st,np.uint32),ct.byref(sz))
        self.ob=(np.ctypeslib.as_array(p,shape=(4*sz.value,)).reshape(-1,4).copy()
                 if sz.value else np.zeros((0,4),np.uint32))
        self.bad=scan(g,7).tolist();self.full=(1<<n)-1;self.cache={}
        z=1-np.array(self.bad,np.int32)
        for i in range(n):
            col=z.reshape(-1,2,1<<i)
            col[:,1,:]+=col[:,0,:]
        r,d=self.ob[:,:2].T;x=self.full^d;self.count=z[x]-z[x^(1<<r)]
    def dom(self,i):
        if i not in self.cache:
            r,d=map(int,self.ob[i,:2]);f=self.full^d^(1<<r);x=f;D=[]
            while True:
                t=x|1<<r
                if not self.bad[t]:D.append(t)
                if not x:break
                x=(x-1)&f
            self.cache[i]=tuple(reversed(D));assert len(D)==self.count[i]
        return self.cache[i]
    def first(self):
        ii=np.flatnonzero(self.count==self.count.min())
        return int(min(ii,key=lambda i:(int(self.ob[i,0]),tuple(bits(int(self.ob[i,1]))))))
    def describe(self,i):
        r,d,c,m=map(int,self.ob[i]);C,M=dec(c),dec(m)
        assert C+(r,) in self.st
        nb=[v|1<<j for j,v in enumerate(self.g)]
        assert all(nb[v]>>z&1 for v,z in zip(C,M)) and d==sum(1<<j for j in set(M))
        assert not any(nb[v]>>r&1 for v in C)
        assert not any(all(not nb[v]>>j&1 for v in M) for j in bits(nb[r]))
        D=self.dom(i);assert D==direct(self.g,r,d)
        return r,C,M,D

def screen(N):
    ds=[];indices=[];seen=set();types=set()
    for size in range(1,9):
        for i in np.flatnonzero(N.count==size):
            D=N.dom(i)
            if D in seen:continue
            seen.add(D)
            if len(types.union(D))>60 or any(a.issubset(D) for a in ds):continue
            types.update(D);indices.append(int(i));ds.append(set(D))
            if len(ds)==72:break
        if len(ds)==72:break
    if len(ds)<3:return None
    ts=sorted(types);q=len(ts);ids={t:i for i,t in enumerate(ts)}
    pair=scan(N.g,6,ts);tri=scan(N.g,5,ts);co=np.zeros((q,q),np.uint64)
    lib.compat(q,pair,tri,co)
    cc=co.tolist();dd=[tuple(ids[t] for t in D) for D in ds]
    masks=[sum(1<<i for i in d) for d in dd]
    for i,j in I.combinations(range(len(dd)),2):
        a=0
        for x in dd[i]:
            for y in dd[j]:a|=cc[x][y]
        if not a:return ("pair",indices[i],indices[j])
        for k in range(j+1,len(dd)):
            if not a&masks[k]:
                # Require that all three *individual pairs* have a model.
                if (any(cc[x][y] for x in dd[i] for y in dd[k])
                    and any(cc[x][y] for x in dd[j] for y in dd[k])):
                    return ("triple",indices[i],indices[j],indices[k])
    return None

def fullpair(N):
    domains=sorted(set(N.dom(i) for i in range(len(N.ob))),key=lambda d:(len(d),d))
    ds=[];bds=[]
    for D in domains:
        a=sum(1<<t for t in D)
        if not any(a&b==b for b in bds):ds.append(D);bds.append(a)
    ts=sorted({t for D in ds for t in D});ids={t:i+1 for i,t in enumerate(ts)}
    pair=scan(N.g,6,ts)
    aa,bb=np.nonzero(np.triu(pair==3,1))
    with Solver(name='m22',bootstrap_with=[[ids[t] for t in D] for D in ds]) as s:
        for i,j in zip(aa.tolist(),bb.tolist()):s.add_clause([-i-1,-j-1])
        if not s.solve():return False,0
        yes={v for v in s.get_model() if v>0}
        A=[]
        for D in ds:
            if not any(t in D for t in A):A.append(next(t for t in D if ids[t] in yes))
    assert all(any(t>>int(r)&1 and not t&int(d) for t in A) for r,d in N.ob[:,:2])
    for a,b in I.combinations(A,2):
        h=add(N.g,a)
        assert any(not path(add(h,b|e<<len(N.g))) for e in (0,1))
    return True,len(A)

def replay(N,inds):
    # Enumerate assignments of one witness type per chosen demand; clauses
    # refer only to the actual path vertices and freshly chosen mutual edges.
    D=[N.describe(i)[-1] for i in inds];n=len(N.g)
    ts=sorted(set().union(*D));ids={t:i+1 for i,t in enumerate(ts)}
    ev={p:i+len(ts)+1 for i,p in enumerate(I.combinations(ts,2))}
    cuts={};cnf=[[ids[t] for t in dom] for dom in D]
    for a in I.product(*D):
        sel=sorted(set(a));pp=list(I.combinations(sel,2))
        for b in range(1<<len(pp)):
            on={e for j,e in enumerate(pp) if b>>j&1};h=N.g
            for j,t in enumerate(sel):
                h=add(h,t|sum(1<<(n+l) for l in range(j) if (sel[l],t) in on))
            p=path(h);assert p and check(h,p)
            ii=sorted(v-n for v in p if v>=n);T=tuple(sel[j] for j in ii)
            c=tuple([-ids[t] for t in T]+[-ev[k] if k in on else ev[k] for k in I.combinations(T,2)])
            cuts[c]=(T,tuple(v if v<n else n+ii.index(v-n) for v in p))
    for c,(T,p) in cuts.items():
        h=N.g
        for i,t in enumerate(T):
            h=add(h,t|sum(1<<(n+j) for j in range(i) if -ev[T[j],t] in c))
        assert check(h,p)
    cnf+=list(cuts)
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve();pr=s.get_proof()
    def conflict(A):
        a=set(A)
        if any(-l in a for l in a):return True
        while True:
            l=len(a)
            for c in cnf:
                if any(v in a for v in c):continue
                rem=[v for v in c if -v not in a]
                if not rem:return True
                if len(rem)==1:a.add(rem[0])
            if len(a)==l:return False
    steps=0
    for line in pr:
        if line.startswith("d"):continue
        c=list(map(int,line.split()));assert c.pop()==0
        assert conflict([-x for x in c]);cnf.append(c);steps+=1
    assert conflict([])
    return len(cuts),steps

def sibling(g,st):
    N=Node(g,st);i=N.first();r,C,M,D=N.describe(i)
    print("267 sibling trace:",len(g),r,C,M,D,flush=True)
    assert len(g)<21 and len(D)<5
    for t in D:sibling(add(g,t),st+(tuple(sorted(M))+(len(g),),))

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None
    lib.compat.argtypes=[ct.c_int,P(np.uint8),P(np.uint8),P(np.uint64)];lib.compat.restype=None
    lib.moves.argtypes=[ct.c_int,P(np.uint32),ct.c_int,P(np.uint32),ct.POINTER(ct.c_int)]
    lib.moves.restype=ct.POINTER(ct.c_uint32)
    lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint32),ct.POINTER(ct.c_int)]
    sibling(add(seed(267),2993),ROOT+((1,2,3,6,10,12),))
    prior={794,792,538,391,263,143,135,133,87,71,59,23,15,11,7,5}
    stats=Counter();strong=[];closed=[];start=time.monotonic();done=0
    for m in [267]+[i for i in range(1024) if i!=267]:
        if time.monotonic()-start>247:break
        g=seed(m)
        if m in prior or path(g):continue
        R=Node(g,ROOT)
        i=R.first();D=R.dom(i)
        if not D:continue
        f=screen(R);stats["root",f[0] if f else "pass"]+=1
        if f:
            print("ROOT obstruction",m,f[0],[R.describe(j) for j in f[1:]],replay(R,f[1:]),flush=True)
            closed.append(m);done+=1;continue
        M=tuple(sorted(dec(R.ob[i,3])))+(12,);allclosed=True
        for t in D:
            N=Node(add(g,t),ROOT+(M,))
            if not N.count.min():
                assert not N.describe(N.first())[-1]
                stats["child","empty"]+=1;continue
            f=screen(N);stats["child",f[0] if f else "pass"]+=1
            if not f:allclosed=False;continue
            cert=replay(N,f[1:])
            if f[0]=="triple":
                sat,q=fullpair(N);stats["triple","global pairs SAT" if sat else "global pairs UNSAT"]+=1
                if sat:
                    strong.append((m,t))
                    print("globally pair-supported child",m,t,len(N.ob),q,
                          [N.describe(j) for j in f[1:]],"path cuts/RUP",cert,flush=True)
        if allclosed:closed.append(m)
        done+=1
    print("pair-SAT roots swept",done,"stats",sorted(stats.items()),"closed by this screen",closed,
          "higher-order child certificates",strong,"seconds",round(time.monotonic()-start,1))
```

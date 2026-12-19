```python
import ctypes as ct
import itertools as I
import subprocess, tempfile, time
from collections import Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Minimize the mask-267 obstruction, then investigate its OTHER root branch.
# A local SAT success only discharges the attempted pruning test. It never
# declares a game state winning or discards untested sibling obligations.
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
struct T{
 unordered_map<int,vector<int>> pat; L low[64][64]={};
 T(){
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
 static T tab;U full=(1u<<n)-1;
 fill(good,good+(1u<<(n-6)),~L(0));
 for(U s=127;s<=full;){
  U S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;
  for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=tab.pat.find(m);if(it==tab.pat.end())continue;
  for(int a:it->second){
   U req=0;
   for(int i=0;i<7;i++)if(a>>i&1)req|=1u<<ix[i];
   U free=(full^S)>>6,hi=req>>6;L mask=~tab.low[S&63][req&63];
   for(U x=free;;x=(x-1)&free){good[x|hi]&=mask;if(!x)break;}
  }
 }
 for(U x=0;x<=full;x++)sum[x]=int(good[x>>6]>>(x&63)&1);
 for(int i=0;i<n;i++)for(U s=0;s<=full;s+=2u<<i)
  for(U a=s;a<s+(1u<<i);a++)sum[a+(1u<<i)]+=sum[a];
}
struct Move{
 int r;U C[5],nb[32];vector<U> result;unordered_set<L> seen;
 void go(int i,U d,U cov,U code,U orig){
  if(i==5){
   L key=(L(r)<<32)|d;
   if(!(nb[r]&~cov)&&seen.insert(key).second)result.insert(result.end(),{U(r),d,orig,code});
   return;
  }
  for(U x=nb[C[i]];x;x&=x-1){
   U j=__builtin_ctz(x);
   go(i+1,d|(1u<<j),cov|nb[j],code|(j<<(5*i)),orig);
  }
 }
};
extern "C" const U* moves(int n,const U*g,int q,const U*states,int*sz){
 static vector<U> out;Move a;
 for(int i=0;i<n;i++)a.nb[i]=g[i]|(1u<<i);
 for(int j=0;j<q;j++){
  U code=0;
  for(int i=0;i<5;i++){a.C[i]=states[6*j+i];code|=a.C[i]<<(5*i);}
  a.r=states[6*j+5];a.go(0,0,0,0,code);
 }
 out.swap(a.result);*sz=out.size()/4;return out.data();
}
bool dfs(const L*g,int v,L av,int d,int*p){
 p[d]=v;if(d==7)return true;
 for(L x=g[v]&av;x;x&=x-1)if(dfs(g,__builtin_ctzll(x),av&~g[v],d+1,p))return true;
 return false;
}
extern "C" int path(int n,const L*g,int*p){
 for(int i=0;i<n;i++)if(dfs(g,i,((1ull<<n)-1)^(1ull<<i),0,p))return 1;
 return 0;
}
'''
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x^=a
def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=(tuple(range(5))+(6,),)+tuple(tuple(j for j in range(6) if j!=i)+(7+i,) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def path(g):
    assert len(g)<64
    p=(ct.c_int*8)()
    return tuple(p) if lib.path(len(g),(ct.c_uint64*len(g))(*g),p) else None
def check(g,p):
    return len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def dec(x):return tuple((int(x)>>(5*i))&31 for i in range(5))
def direct(g,r,d):
    f=((1<<len(g))-1)^d^(1<<r);x=f;D=[]
    while True:
        t=x|1<<r;p=path(add(g,t))
        if p:assert check(add(g,t),p)
        else:D.append(t)
        if not x:return tuple(reversed(D))
        x=(x-1)&f
def checkedmove(g,st,row):
    r,d,c,m=map(int,row);C,M=dec(c),dec(m)
    assert C+(r,) in st and all((g[v]|1<<v)>>z&1 for v,z in zip(C,M))
    assert d==sum(1<<j for j in set(M))
    assert all(not (g[v]|1<<v)>>r&1 for v in C)
    cov=0
    for v in M:cov|=g[v]|1<<v
    assert not (g[r]|1<<r)&~cov

class Node:
    def __init__(self,g,st):
        self.g,self.st=g,st;n=len(g)
        a=np.array(g,np.uint32);sz=ct.c_int()
        p=lib.moves(n,a,len(st),np.array(st,np.uint32),ct.byref(sz))
        self.ob=(np.ctypeslib.as_array(p,shape=(4*sz.value,)).reshape(-1,4).copy()
                 if sz.value else np.zeros((0,4),np.uint32))
        self.full=(1<<n)-1
        self.good=np.empty(1<<(n-6),np.uint64);z=np.empty(1<<n,np.int32)
        lib.prep(n,a,self.good,z);self.words=self.good.tolist()
        r,d=self.ob[:,:2].T;x=self.full^d
        self.count=z[x]-z[x^(1<<r)]
        self.cache={}
    def domain(self,i):
        if i not in self.cache:
            r,d=map(int,self.ob[i,:2]);f=self.full^d^(1<<r);x=f;D=[]
            while True:
                t=x|1<<r
                if self.words[t>>6]>>(t&63)&1:D.append(t)
                if not x:break
                x=(x-1)&f
            self.cache[i]=tuple(reversed(D))
            assert len(D)==self.count[i]
        return self.cache[i]
    def first(self):
        ix=np.flatnonzero(self.count==self.count.min())
        return int(min(ix,key=lambda i:(int(self.ob[i,0]),tuple(bits(int(self.ob[i,1]))))))
    def short(self,cap):
        ret=[];seen=set()
        for size in range(int(self.count.min()),min(10,int(self.count.max()))+1):
            for i in np.flatnonzero(self.count==size):
                D=self.domain(i)
                if D in seen:continue
                seen.add(D)
                if any(set(E)<=set(D) for _,E in ret):continue
                ret.append((int(i),D))
                if len(ret)==cap:return ret
        return ret

def rup(cnf):
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve();pr=s.get_proof()
    def conflict(f,A):
        a=set(A)
        if any(-l in a for l in a):return True
        while True:
            l=len(a)
            for c in f:
                if any(v in a for v in c):continue
                rem=[v for v in c if -v not in a]
                if not rem:return True
                if len(rem)==1:a.add(rem[0])
            if len(a)==l:return False
    f=list(cnf);q=0
    for line in pr:
        if line.startswith("d"):continue
        c=list(map(int,line.split()));assert c.pop()==0
        assert conflict(f,[-x for x in c]);f.append(c);q+=1
    assert conflict(f,[])
    return q

def joint(N,cap,iterations):
    g=N.g;n=len(g);sub=N.short(cap)
    if len(sub)<2:return None
    ids={t:i+1 for i,t in enumerate(sorted(set(t for _,D in sub for t in D)))}
    ts=list(ids);q=len(ids);ev={};cuts=[]
    def edge(a,b):
        key=tuple(sorted((a,b)))
        if key not in ev:ev[key]=q+1+len(ev)
        return ev[key]
    cnf=[[ids[t] for t in D] for _,D in sub]
    with Solver(name='g4',bootstrap_with=cnf) as s:
        for iteration in range(iterations):
            if not s.solve():
                for i,D in sub:
                    r,d=map(int,N.ob[i,:2]);checkedmove(g,N.st,N.ob[i])
                    assert D==direct(g,r,d)
                inv={v:k for k,v in ev.items()}
                for c,p in cuts:
                    chosen=[ts[-x-1] for x in c if abs(x)<=q]
                    on={inv[-x] for x in c if x < -q}
                    h=g
                    for i,t in enumerate(chosen):
                        h=add(h,t|sum(1<<(n+j) for j in range(i)
                                      if tuple(sorted((chosen[j],t))) in on))
                    assert check(h,p)
                r=rup(cnf)
                return (len(sub),len(cuts),max((sum(abs(x)<=q for x in c) for c,p in cuts),default=0),r)
            model={v for v in s.get_model() if v>0}
            chosen=[]
            for _,D in sub:
                if not any(t in D for t in chosen):
                    chosen.append(next(t for t in D if ids[t] in model))
            h=g
            for i,t in enumerate(chosen):
                h=add(h,t|sum(1<<(n+j) for j in range(i)
                              if ev.get(tuple(sorted((chosen[j],t)))) in model))
            p=path(h)
            if p is None:return None
            assert check(h,p)
            ii=sorted(v-n for v in p if v>=n)
            c=[-ids[chosen[i]] for i in ii]
            for i,j in I.combinations(ii,2):
                v=edge(chosen[i],chosen[j]);c.append(-v if v in model else v)
            pp=tuple(v if v<n else n+ii.index(v-n) for v in p)
            cnf.append(c);cuts.append((c,pp));s.add_clause(c)
    return None

def triple():
    g=add(seed(267),912);n=len(g)
    st=ROOT+((1,2,3,6,10,12),)
    N=Node(g,st);T=[]
    for d in (1113,115,2131):
        (i,)=np.flatnonzero((N.ob[:,0]==12)&(N.ob[:,1]==d))
        checkedmove(g,st,N.ob[i]);D=direct(g,12,d);assert len(D)==1;T+=D
        print("required move",dec(N.ob[i,2]),dec(N.ob[i,3]),"unique type",D[0])
    pairs=list(I.combinations(range(3),2));forced=[]
    for i,j in pairs:
        ok=[e for e in (0,1) if not path(add(add(g,T[i]),T[j]|e<<n))]
        assert ok;forced.append(ok)
    print("triple mask order",T,"pair order",pairs,"pair-admissible values",forced)
    for e in I.product((0,1),repeat=3):
        h=g
        for i,t in enumerate(T):
            h=add(h,t|sum(e[pairs.index((j,i))]<<(n+j) for j in range(i)))
        p=path(h);assert p and check(h,p)
        if all(v in ok for v,ok in zip(e,forced)):assert all(n+j in p for j in range(3))
        print("edge bits",e,"path",p)
    print("all other root types:",direct(seed(267),7,1102),flush=True)

def search(g,st,depth):
    if time.monotonic()>=deadline or len(g)>limit:return "open"
    N=Node(g,st);stats["nodes"]+=1
    if not len(N.ob):return "open"
    i=N.first();r,d,c,m=map(int,N.ob[i]);D=N.domain(i)
    checkedmove(g,st,N.ob[i])
    if not D:
        assert not direct(g,r,d)
        stats["verified empty"]+=1;return "closed"
    if len(D)<=5:
        J=joint(N,12,65)
        if J is not None:
            stats["verified joint"]+=1
            if len(examples)<4:examples.append((len(g),J))
            return "closed"
    if time.monotonic()>=deadline or len(g)==limit or len(D)>8:return "open"
    assert D==direct(g,r,d)
    M=tuple(sorted(dec(m)))+(len(g),)
    ok=True
    for t in D:
        ans=search(add(g,t),st+(M,),depth+1)
        if depth==0:
            print("  child branch",r,dec(c),dec(m),t,ans,flush=True)
        if ans!="closed":ok=False
        if time.monotonic()>=deadline:return "open"
    return "closed" if ok else "open"

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.prep.argtypes=[ct.c_int,P(np.uint32),P(np.uint64),P(np.int32)];lib.prep.restype=None
    lib.moves.argtypes=[ct.c_int,P(np.uint32),ct.c_int,P(np.uint32),ct.POINTER(ct.c_int)]
    lib.moves.restype=ct.POINTER(ct.c_uint32)
    lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_int)]
    triple();start=time.monotonic()
    for m,rootchoice,budget,limit in [(267,2993,62,20),(267,912,6,19),(563,None,20,19),
                                      (803,None,15,19),(1022,None,48,19),(943,None,28,19),
                                      (27,None,25,19),(31,None,23,19),(1023,None,18,19)]:
        if time.monotonic()-start>228:break
        g=seed(m);st=ROOT
        if rootchoice is not None:
            N=Node(g,st);i=N.first()
            assert rootchoice in N.domain(i)
            st=st+(tuple(sorted(dec(N.ob[i,3])))+(len(g),),);g=add(g,rootchoice)
        deadline=time.monotonic()+budget;stats=Counter();examples=[]
        res=search(g,st,0)
        print("mask",m,"root choice",rootchoice,"result",res,"counts",dict(stats),
              "joint examples (order, demands/cuts/max arity/RUP additions)",examples,flush=True)
```

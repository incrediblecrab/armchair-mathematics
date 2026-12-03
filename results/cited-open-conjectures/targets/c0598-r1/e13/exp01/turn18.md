```python
import ctypes as ct
import itertools as I
import hashlib, json, math, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Audit the five-demand obstruction for 571 independently of SAT core
# extraction. Then keep the other three root branches as separate games.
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
struct DB {
 unordered_map<int,vector<int>> pat; L low[64][64]={};
 DB(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{if(p[0]>p[7])continue;int pos[8],m=0,z=0,a=0;
   for(int i=0;i<8;i++)pos[p[i]]=i;
   for(int i=0;i<7;i++){
    for(int j=i+1;j<7;j++,z++)m|=int(abs(pos[i]-pos[j])==1)<<z;
    a|=int(abs(pos[i]-pos[7])==1)<<i;
   }
   pat[m].push_back(a);
  }while(next_permutation(p.begin(),p.end()));
  for(int m=0;m<64;m++)for(int x=0;x<64;x++)low[m][x&m]|=L(1)<<x;
 }
};
extern "C" void prep(int n,const U*g,L*ok,int*z){
 static DB P;U full=(1u<<n)-1;
 fill(ok,ok+(1u<<(n-6)),~L(0));
 for(U s=127;s<=full;){
  U S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=P.pat.find(m);if(it==P.pat.end())continue;
  for(int a:it->second){
   U req=0;for(int i=0;i<7;i++)if(a>>i&1)req|=1u<<ix[i];
   U free=(full^S)>>6,hi=req>>6;L mask=~P.low[S&63][req&63];
   for(U x=free;;x=(x-1)&free){ok[x|hi]&=mask;if(!x)break;}
  }
 }
 for(U x=0;x<=full;x++)z[x]=int(ok[x>>6]>>(x&63)&1);
 for(int i=0;i<n;i++)for(U s=0;s<=full;s+=2u<<i)
  for(U a=s;a<s+(1u<<i);a++)z[a+(1u<<i)]+=z[a];
}
struct Move{
 int r;U C[5],nb[32];vector<U> result;unordered_set<L> seen;
 void go(int i,U d,U cov,U code,U orig){
  if(i==5){if(!(nb[r]&~cov)&&seen.insert((L(r)<<32)|d).second)
    result.insert(result.end(),{U(r),d,orig,code});return;}
  for(U x=nb[C[i]];x;x&=x-1){
   U j=__builtin_ctz(x);go(i+1,d|(1u<<j),cov|nb[j],code|(j<<(5*i)),orig);}
 }
};
extern "C" const U* moves(int n,const U*g,int q,const U*st,int*sz){
 static vector<U> out;Move a;
 for(int i=0;i<n;i++)a.nb[i]=g[i]|(1u<<i);
 for(int j=0;j<q;j++){
  U code=0;for(int i=0;i<5;i++){a.C[i]=st[6*j+i];code|=a.C[i]<<(5*i);}
  a.r=st[6*j+5];a.go(0,0,0,0,code);}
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
    ee=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    ee += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in ee:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=(tuple(range(5))+(6,),)+tuple(tuple(j for j in range(6) if j!=i)+(7+i,) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def path(g):
    assert len(g)<64
    p=(ct.c_int*8)()
    return tuple(p) if lib.path(len(g),(ct.c_uint64*len(g))(*g),p) else None
def check(g,p):
    assert len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def dec(x):return tuple((int(x)>>(5*i))&31 for i in range(5))
def direct(g,r,d):
    f=((1<<len(g))-1)^d^(1<<r);x=f;D=[]
    while True:
        t=x|1<<r;h=add(g,t);p=path(h)
        if p:check(h,p)
        else:D.append(t)
        if not x:return tuple(reversed(D))
        x=(x-1)&f

class Node:
    def __init__(self,g,st):
        self.g,self.st=g,st;n=len(g)
        a=np.array(g,np.uint32);sz=ct.c_int()
        p=lib.moves(n,a,len(st),np.array(st,np.uint32),ct.byref(sz))
        self.ob=(np.ctypeslib.as_array(p,shape=(4*sz.value,)).reshape(-1,4).copy()
                 if sz.value else np.zeros((0,4),np.uint32))
        self.full=(1<<n)-1
        good=np.empty(1<<(n-6),np.uint64);z=np.empty(1<<n,np.int32)
        lib.prep(n,a,good,z);self.words=good.tolist()
        r,d=self.ob[:,:2].T;x=self.full^d;self.count=z[x]-z[x^(1<<r)];self.cache={}
    def first(self):
        ii=np.flatnonzero(self.count==self.count.min())
        return int(min(ii,key=lambda i:(int(self.ob[i,0]),tuple(bits(int(self.ob[i,1]))))))
    def dom(self,i):
        if i not in self.cache:
            r,d=map(int,self.ob[i,:2]);f=self.full^d^(1<<r);x=f;D=[]
            while True:
                t=x|1<<r
                if self.words[t>>6]>>(t&63)&1:D.append(t)
                if not x:break
                x=(x-1)&f
            self.cache[i]=tuple(reversed(D));assert len(D)==self.count[i]
        return self.cache[i]
    def verified(self,i):
        r,d,c,m=map(int,self.ob[i]);C,M=dec(c),dec(m)
        assert C+(r,) in self.st
        nb=[v|1<<j for j,v in enumerate(self.g)]
        assert all(nb[v]>>z&1 for v,z in zip(C,M)) and d==sum(1<<j for j in set(M))
        assert not any(nb[v]>>r&1 for v in C)
        assert not any(all(not nb[v]>>j&1 for v in M) for j in bits(nb[r]))
        D=self.dom(i);assert D==direct(self.g,r,d)
        return r,C,M,D

def make(g,S,e):
    n=len(g);pp=list(I.combinations(range(len(S)),2));on={p for i,p in enumerate(pp) if e>>i&1}
    app=[]
    for j,t in enumerate(S):
        a=t|sum(1<<(n+i) for i in range(j) if (i,j) in on)
        app.append(a);g=add(g,a)
    return g,app

def audit571(h,st):
    K=[(7,566),(9,55),(7,4652),(9,2326),(7,6157)]
    N=Node(h,st);D=[]
    for r,d in K:
        (i,)=np.flatnonzero((N.ob[:,0]==r)&(N.ob[:,1]==d))
        rec=N.verified(i);D.append(rec[-1]);print("571 core move:",rec)
    allowed={};hist=Counter()
    def settings(S):
        if S not in allowed:
            ans=[]
            for e in range(1<<(len(S)*(len(S)-1)//2)):
                g,_=make(h,S,e);p=path(g)
                if p:check(g,p)
                else:ans.append(e)
            allowed[S]=ans
        return allowed[S]
    union=set()
    for a in I.product(*D):
        S=tuple(sorted(set(a)));union.add(S)
        if any(not settings(P) for P in I.combinations(S,2)):
            hist["pair already impossible"]+=1;continue
        if any(not settings(P) for P in I.combinations(S,3)):
            hist["intrinsically impossible triple necessary"]+=1;continue
        hist["needs shared edge test"]+=1
        assert not settings(S)
    print("571 exact five-demand witness selections",math.prod(map(len,D)),
          "distinct representative sets",len(union),dict(hist),flush=True)
    for skip in range(5):
        Slist=sorted({tuple(sorted(set(a))) for a in I.product(*(D[:skip]+D[skip+1:]))},
                     key=lambda a:(len(a),a))
        for S in Slist:
            if any(not settings(P) for P in I.combinations(S,2)):continue
            val=settings(S)
            if val:
                h2,app=make(h,S,val[0])
                assert path(h2) is None and all(any(t>>r&1 and not t&d for t in S)
                                                 for j,(r,d) in enumerate(K) if j!=skip)
                print("omit",K[skip],"full P8-free append masks",app,flush=True)
                break
        else:print("omit",K[skip],"still impossible",flush=True)

# For additional game-tree closures, use a small SAT instance with replayed
# concrete path clauses. Verify UNSAT by unit propagation of each proof line.
def rup(f):
    with Solver(name='g4',bootstrap_with=f,with_proof=True) as s:
        assert not s.solve();pr=s.get_proof()
    def conflict(A):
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
    for line in pr:
        if line.startswith("d"):continue
        c=list(map(int,line.split()));assert c.pop()==0
        assert conflict([-x for x in c]);f.append(c)
    assert conflict([])

def smalljoint(N):
    g=N.g;n=len(g);ii=[];ds=[];old=set()
    for size in range(1,7):
        for i in np.flatnonzero(N.count==size):
            D=N.dom(i)
            if D in old:continue
            old.add(D)
            if any(set(E)<=set(D) for E in ds):continue
            ii.append(i);ds.append(D)
            if len(ds)==16:break
        if len(ds)==16:break
    if len(ds)<2:return None
    ids={t:i+1 for i,t in enumerate(sorted(set().union(*ds)))};q=len(ids);ev={}
    clauses=[[ids[t] for t in D] for D in ds];cuts=[]
    def edge(a,b):
        k=tuple(sorted((a,b)))
        if k not in ev:ev[k]=q+1+len(ev)
        return ev[k]
    with Solver(name="m22",bootstrap_with=clauses) as s:
        for _ in range(100):
            if not s.solve():
                for i in ii:N.verified(i)
                for c,T,p in cuts:
                    h=g
                    for j,t in enumerate(T):
                        h=add(h,t|sum(1<<(n+l) for l in range(j) if -edge(T[l],t) in c))
                    check(h,p)
                rup(clauses[:])
                return ("joint",len(ds),len(cuts),hashlib.sha256(repr(cuts).encode()).hexdigest())
            yes={v for v in s.get_model() if v>0}
            sel=[]
            for D in ds:
                if not any(t in D for t in sel):sel.append(next(t for t in D if ids[t] in yes))
            h=g
            for i,t in enumerate(sel):
                h=add(h,t|sum(1<<(n+j) for j in range(i) if ev.get(tuple(sorted((sel[j],t)))) in yes))
            p=path(h)
            if not p:return None
            check(h,p)
            inds=sorted(v-n for v in p if v>=n);T=tuple(sel[i] for i in inds)
            c=[-ids[t] for t in T]
            for a,b in I.combinations(T,2):
                v=edge(a,b);c.append(-v if v in yes else v)
            pp=tuple(v if v<n else n+inds.index(v-n) for v in p)
            cuts.append((c,T,pp));clauses.append(c);s.add_clause(c)
    return None

def search(g,st):
    if time.monotonic()>=deadline:return None
    N=Node(g,st);counts["nodes"]+=1
    if not len(N.ob):return None
    i=N.first();r,d,c,m=map(int,N.ob[i]);D=N.dom(i)
    if not D:
        N.verified(i);counts["empty"]+=1;return ("empty",r,dec(c),dec(m))
    if len(D)<=5:
        J=smalljoint(N)
        if J is not None:counts["joint"]+=1;return J
    if len(g)>=20 or len(D)>8:return None
    N.verified(i);M=tuple(sorted(dec(m)))+(len(g),);kids=[]
    for t in D:
        sub=search(add(g,t),st+(M,))
        if sub is None:return None
        kids.append((t,sub))
    return (r,dec(c),dec(m),kids)

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.prep.argtypes=[ct.c_int,P(np.uint32),P(np.uint64),P(np.int32)];lib.prep.restype=None
    lib.moves.argtypes=[ct.c_int,P(np.uint32),ct.c_int,P(np.uint32),ct.POINTER(ct.c_int)]
    lib.moves.restype=ct.POINTER(ct.c_uint32);lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_int)]
    g=seed(571);N=Node(g,ROOT);r,C,M,D=N.verified(N.first())
    print("571 root",r,C,M,D,flush=True)
    st=ROOT+(tuple(sorted(M))+(12,),)
    audit571(add(g,3425),st)
    for t in D:
        if t==3425:continue
        counts=Counter();deadline=time.monotonic()+56
        tree=search(add(g,t),st)
        print("571 sibling",t,"closed",tree is not None,"nodes",dict(counts),
              "tree",repr(tree) if tree is None or len(repr(tree))<2800
              else hashlib.sha256(repr(tree).encode()).hexdigest(),flush=True)
```

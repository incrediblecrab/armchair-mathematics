```python
import ctypes as ct, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Freeze a child's demands. Condition on a witness of its smallest domain,
# then allow both possible incidences to it for every other witness. Pair
# incompatibility in the conditioned instance can expose three-witness paths.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using B=unsigned char;
struct Pat{int a,b,e;};
struct DB{
 unordered_map<int,vector<Pat>> t[2];
 DB(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{if(p[0]>p[7])continue;int pos[8];for(int i=0;i<8;i++)pos[p[i]]=i;
   auto E=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
   for(int k=6;k<=7;k++){
    int m=0,z=0,a=0,b=0;
    for(int i=0;i<k;i++){for(int j=i+1;j<k;j++,z++)m|=int(E(i,j))<<z;
     a|=int(E(i,k))<<i;if(k==6)b|=int(E(i,7))<<i;}
    t[k-6][m].push_back({a,b,k==6&&E(6,7)});
   }
  }while(next_permutation(p.begin(),p.end()));
 }
};
extern "C" void scan(int n,const U*g,int k,int q,const U*t,B*out){
 static DB T;auto&db=T.t[k-6];U full=(1u<<n)-1;
 for(U s=(1u<<k)-1;s<=full;){
  auto S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=db.find(m);if(it==db.end())continue;
  if(k==7){
   for(auto p:it->second){U a=0,free=full^S;for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
    for(U x=free;;x=(x-1)&free){out[x|a]=1;if(!x)break;}}
  }else{
   array<vector<int>,64>b;
   for(int j=0;j<q;j++){int a=0;for(int i=0;i<6;i++)a|=((t[j]>>ix[i])&1)<<i;b[a].push_back(j);}
   for(auto p:it->second)for(int i:b[p.a])for(int j:b[p.b])out[size_t(i)*q+j]|=1<<p.e;
  }
 }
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
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def path(g):
    p=(ct.c_int*8)()
    return tuple(p) if lib.path(len(g),(ct.c_uint32*len(g))(*g),p) else None
def check(g,p):
    assert len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def scan(g,k,ts=()):
    t=np.array(ts,np.uint32);q=len(t)
    a=np.zeros(1<<len(g) if k==7 else (q,q),np.uint8)
    lib.scan(len(g),np.array(g,np.uint32),k,q,t,a)
    return a
def obs(g,st):
    nb=[x|1<<j for j,x in enumerate(g)];opt=[tuple(bits(a)) for a in nb];ob={}
    for C,r in st:
        assert all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for v in M:cov|=nb[v];d|=1<<v
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    return ob
def raw(g,ob):
    bad=scan(g,7).tolist();full=(1<<len(g))-1;ds={}
    for r,d in ob:
        a=full^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not bad[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        ds[r,d]=tuple(reversed(ls))
    return ds
def first(ds):
    return min(ds,key=lambda k:(len(ds[k]),k[0],tuple(bits(k[1]))))
def direct(g,r,d):
    f=((1<<len(g))-1)^d^(1<<r);x=f;D=[]
    while True:
        t=x|1<<r;h=add(g,t);p=path(h)
        if p:check(h,p)
        else:D.append(t)
        if not x:return tuple(reversed(D))
        x=(x-1)&f
def checkmove(g,st,k,mv):
    r,d=k;C,M=mv;nb=[x|1<<i for i,x in enumerate(g)]
    assert (C,r) in st and all(nb[c]>>v&1 for c,v in zip(C,M))
    assert d==sum(1<<v for v in set(M))
    assert not any(all(not nb[v]>>x&1 for v in M) for x in bits(nb[r]))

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
    steps=0
    for line in pr:
        if line.startswith("d"):continue
        c=list(map(int,line.split()));assert c.pop()==0
        assert conflict([-x for x in c]);f.append(c);steps+=1
    assert conflict([])
    return steps

def pair(g,ds,cap):
    # This prefix can certify UNSAT but not SAT of the full host problem.
    keys=[];packed=[];univ=set()
    for k in sorted(ds,key=lambda k:(len(ds[k]),k)):
        if not ds[k]:return [k]
        a=sum(1<<t for t in ds[k])
        if any(a&b==b for b in packed):continue
        if len(univ.union(ds[k]))>cap:continue
        univ.update(ds[k]);keys.append(k);packed.append(a)
        if len(keys)>=150 or len(univ)>=cap:break
    if not keys:return None
    ts=sorted(univ);q=len(ts);ids={t:i+1 for i,t in enumerate(ts)}
    cnf=[[ids[t] for t in ds[k]] for k in keys];p2=scan(g,6,ts)
    aa,bb=np.nonzero(np.triu(p2==3,1));guards=[q+i+1 for i in range(len(keys))]
    with Solver(name='m22',bootstrap_with=[c+[-v] for c,v in zip(cnf,guards)]) as s:
        for i,j in zip(aa.tolist(),bb.tolist()):s.add_clause([-i-1,-j-1])
        if s.solve(assumptions=guards):return None
        a=s.get_core()
        for v in a[:]:
            if v in a and not s.solve(assumptions=[x for x in a if x!=v]):a=s.get_core()
    return [keys[i-q-1] for i in sorted(a)]

def verify(g,st,ob,a,core):
    h=add(g,a);n=len(h);D=[]
    for k in core:
        r,d=k;assert not (a>>r&1 and not a&d)
        checkmove(g,st,k,ob[k]);D.append(direct(h,r,d))
    ts=sorted(set(t for dom in D for t in dom));ids={t:i+1 for i,t in enumerate(ts)}
    clauses=[[ids[t] for t in dom] for dom in D];paths=[];nv=len(ts)
    for x,y in I.combinations(ts,2):
        hh=add(h,x);v=nv+1
        for e in (0,1):
            hhh=add(hh,y|e<<n);p=path(hhh)
            if p is None:continue
            check(hhh,p);assert n in p and n+1 in p
            c=[-ids[x],-ids[y],-v if e else v]
            clauses.append(c);paths.append((x,y,e,p))
        nv=v
    for x,y,e,p in paths:check(add(add(h,x),y|e<<n),p)
    return (len(D),len(paths),rup(clauses))

prior={794,792,538,391,263,143,135,133,87,71,59,23,15,11,7,5}
oldpair={(47,1379),(107,3425),(255,2528),(265,3808),(328,1889),(510,2528),(511,2528),
         (563,200),(575,3138),(622,2529),(638,1440),(891,3296),(892,2529),(895,3296),(1007,2497)}
def frozen(m,t,g,st):
    ob=obs(g,st);ds=raw(g,ob);k=first(ds);D=ds[k]
    if not D:return "empty",0,0
    if (m,t) in oldpair:return "known-pair",0,0
    outcomes=[]
    for a in D:
        h=add(g,a);missing=[j for j in ob if not(a>>j[0]&1 and not a&j[1])]
        sub=raw(h,missing);core=pair(h,sub,210)
        outcomes.append((a,core))
        if core is None and (m,t) not in ((267,912),(571,3425)):
            # An open sibling prevents this test from closing the entire
            # one-round instance; do not promote partial exclusions.
            return "open",sum(z is not None for _,z in outcomes),len(outcomes)
    if any(z is None for _,z in outcomes):return "open",0,len(outcomes)
    checkmove(g,st,k,ob[k]);assert D==direct(g,*k)
    v=[(a,core,verify(g,st,ob,a,core)) for a,core in outcomes]
    print("verified anchored closure",m,t,"second move",k,ob[k],"children",v,flush=True)
    return "higher",len(D),len(D)

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None;lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint32),ct.POINTER(ct.c_int)]
    order=[571,267,1023,1022,31,943,511,639,895,255];stats=Counter();strong=[];allclosed=[]
    start=time.monotonic();done=0;tested=0;conditional=0
    for m in order+[i for i in range(1024) if i not in order]:
        if time.monotonic()-start>243:break
        g=seed(m)
        if m in prior or path(g):continue
        ob=obs(g,ROOT);ds=raw(g,ob);k=first(ds);D=ds[k]
        if not D:continue
        M=tuple(sorted(ob[k][1]));res=[]
        if m==571:print("571 root move/domain",k,ob[k],D,flush=True)
        for t in D:
            typ,closed,tried=frozen(m,t,add(g,t),ROOT+[(M,12)])
            tested+=tried;conditional+=closed;stats[typ]+=1;res.append(typ)
            if typ=="higher":strong.append((m,t))
        if "open" not in res:allclosed.append(m)
        done+=1
        if done%50==0:print("progress",done,dict(stats),round(time.monotonic()-start,1),flush=True)
    print("roots processed",done,"children",dict(stats),"second anchor tests",tested,
          "conditioned contradictions",conditional,"complete higher-order children",strong,
          "whole masks closed by this screen",allclosed,"seconds",round(time.monotonic()-start,1))
```

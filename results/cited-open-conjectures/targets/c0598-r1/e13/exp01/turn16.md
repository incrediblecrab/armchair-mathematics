```python
import ctypes as ct
import itertools as I
import subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# At every first child retain ALL named-move obligations. Test the full
# pair relaxation, then add presence bans on triples from a short-domain
# pool. Absence of such a ban is not evidence that a completion exists.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using B=unsigned char;
struct Pat{int a,b,c,e;};
struct DB{
 unordered_map<int,vector<Pat>> t[3];
 DB(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{if(p[0]>p[7])continue;int pos[8];for(int i=0;i<8;i++)pos[p[i]]=i;
   auto E=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
   for(int k=5;k<=7;k++){
    int m=0,z=0,A[3]={},e=0;
    for(int i=0;i<k;i++){for(int j=i+1;j<k;j++,z++)m|=int(E(i,j))<<z;
     for(int j=k;j<8;j++)A[j-k]|=int(E(i,j))<<i;}
    z=0;for(int i=k;i<8;i++)for(int j=i+1;j<8;j++,z++)e|=int(E(i,j))<<z;
    t[k-5][m].push_back({A[0],A[1],A[2],e});
   }
  }while(next_permutation(p.begin(),p.end()));
 }
};
extern "C" void scan(int n,const U*g,int k,int q,const U*t,B*out){
 static DB T;auto&db=T.t[k-5];U full=(1u<<n)-1;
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
   for(int j=0;j<q;j++){int a=0;for(int i=0;i<k;i++)a|=((t[j]>>ix[i])&1)<<i;b[a].push_back(j);}
   for(auto p:it->second){
    if(k==6)for(int i:b[p.a])for(int j:b[p.b])out[size_t(i)*q+j]|=1<<p.e;
    else if(!b[p.c].empty())for(int i:b[p.a])for(int j:b[p.b])if(i<j){
     B*dst=out+(size_t(i)*q+j)*q;for(int l:b[p.c])if(j<l)dst[l]|=1<<p.e;}
   }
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
def scan(g,k,ts=()):
    t=np.array(ts,np.uint32);q=len(t)
    sh=(1<<len(g),) if k==7 else (q,)*(8-k)
    a=np.zeros(sh,np.uint8);lib.scan(len(g),np.array(g,np.uint32),k,q,t,a)
    return a
def instance(g,st):
    nb=[x|1<<j for j,x in enumerate(g)];opt=[tuple(bits(a)) for a in nb];ob={}
    for C,r in st:
        assert all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for v in M:cov|=nb[v];d|=1<<v
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    bad=scan(g,7).tolist();full=(1<<len(g))-1;raw={}
    for r,d in ob:
        a=full^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not bad[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(ls))
    ks=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    return ob,raw,ks
def direct(g,r,d):
    f=((1<<len(g))-1)^d^(1<<r);x=f;D=[]
    while True:
        t=x|1<<r;h=add(g,t);p=path(h)
        if p:check(h,p)
        else:D.append(t)
        if not x:return tuple(reversed(D))
        x=(x-1)&f
def check(g,p):
    assert len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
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
def certificate(g,st,ob,raw,keys,ts,cnf,p2,triples,solver):
    q=len(ts);core=solver.get_core()
    for v in core[:]:
        if v in core and not solver.solve(assumptions=[x for x in core if x!=v]):
            core=solver.get_core()
    idx=sorted(x-q-1 for x in core)
    ds=[cnf[i] for i in idx];labels=[keys[i] for i in idx]
    for k in labels:
        C,M=ob[k];r,d=k;nb=[x|1<<i for i,x in enumerate(g)]
        assert (C,r) in st and all(nb[c]>>v&1 for c,v in zip(C,M))
        assert not any(all(not nb[v]>>x&1 for v in M) for x in bits(nb[r]))
        assert d==sum(1<<j for j in set(M)) and direct(g,r,d)==raw[k]
    # Prove the compact core afresh, using concrete path clauses rather
    # than trusting a pair/triple lookup bit or the solver's UNSAT flag.
    ev={};cuts={};n=len(g);rounds=0
    def var(i,j):
        k=tuple(sorted((i,j)))
        if k not in ev:ev[k]=q+1+len(ev)
        return ev[k]
    with Solver(name='m22',bootstrap_with=ds) as s:
        while s.solve():
            on={v for v in s.get_model() if v>0}
            sel=[]
            for D in ds:
                if not any(i in D for i in sel):sel.append(next(i for i in D if i in on))
            bad=next((K for K in I.combinations(sorted(sel),2) if p2[K[0]-1,K[1]-1]==3),None)
            if bad is None:
                bad=next(K for K in I.combinations(sorted(sel),3) if K in triples)
            pp=list(I.combinations(bad,2));rows=0
            for e in range(1<<len(pp)):
                active={k for j,k in enumerate(pp) if e>>j&1};h=g
                for j,i in enumerate(bad):
                    h=add(h,ts[i-1]|sum(1<<(n+l) for l in range(j) if (bad[l],i) in active))
                p=path(h);assert p;check(h,p)
                ii=tuple(sorted(v-n for v in p if v>=n));w=tuple(bad[j] for j in ii)
                c=tuple([-i for i in w]+[-var(*k) if k in active else var(*k) for k in I.combinations(w,2)])
                if c not in cuts:
                    cuts[c]=(w,tuple(v if v<n else n+ii.index(v-n) for v in p));s.add_clause(c)
                if not any(l in on if l>0 else -l not in on for l in c):rows+=1
            assert rows>0
            # Add the verified resolvent to accelerate the discovery loop;
            # it is NOT used as an axiom in the final proof.
            s.add_clause([-i for i in bad]);rounds+=1
    for c,(w,p) in cuts.items():
        h=g
        for j,i in enumerate(w):
            h=add(h,ts[i-1]|sum(1<<(n+l) for l in range(j) if -ev[w[l],i] in c))
        check(h,p)
    proof=rup(list(ds)+list(cuts))
    return [(r,d,raw[r,d]) for r,d in labels],len(cuts),proof

def screen(g,st,cap):
    ob,raw,ks=instance(g,st);k=ks[0]
    if not raw[k]:
        assert not direct(g,*k)
        return "empty",None
    keys=[];packed=[]
    for k in ks:
        b=sum(1<<t for t in raw[k])
        if not any(a&b==a for a in packed):keys.append(k);packed.append(b)
    ts=sorted({t for k in keys for t in raw[k]});q=len(ts);ids={t:i+1 for i,t in enumerate(ts)}
    cnf=[[ids[t] for t in raw[k]] for k in keys];guards=[q+i+1 for i in range(len(keys))]
    p2=scan(g,6,ts);aa,bb=np.nonzero(np.triu(p2==3,1));tri=set()
    with Solver(name='m22',bootstrap_with=[d+[-v] for d,v in zip(cnf,guards)]) as s:
        for i,j in zip(aa.tolist(),bb.tolist()):s.add_clause([-i-1,-j-1])
        if not s.solve(assumptions=guards):
            return "pair",certificate(g,st,ob,raw,keys,ts,cnf,p2,tri,s)
        # Preserve a concrete globally pair-compatible cover before adding
        # any ternary bans. Only replay this expensive cover on a new closure.
        on={v for v in s.get_model() if v>0};pairmodel=[]
        for D in cnf:
            if not any(i in D for i in pairmodel):pairmodel.append(next(i for i in D if i in on))
        pool=set()
        for d in cnf:
            if len(pool.union(d))<=cap:pool.update(d)
        pool=sorted(pool);ix=np.array(pool)-1;pp=p2[np.ix_(ix,ix)]
        tr=scan(g,5,[ts[i-1] for i in pool]);w=len(pool)
        ok=np.full((w,w,w),255,np.uint8)
        for p,a,b in ((pp[:,:,None],85,170),(pp[:,None,:],51,204),(pp[None,:,:],15,240)):
            ok &= np.choose(p,[255,b,a,0]).astype(np.uint8)
        x,y,z=np.nonzero((ok!=0)&((ok&~tr)==0))
        for i,j,k in zip(x.tolist(),y.tolist(),z.tolist()):
            assert i<j<k
            a=pool[i],pool[j],pool[k];tri.add(a);s.add_clause([-v for v in a])
        if s.solve(assumptions=guards):return "undecided",len(tri)
        for i,j in I.combinations(pairmodel,2):
            h=add(g,ts[i-1])
            assert any(not path(add(h,ts[j-1]|e<<len(g))) for e in (0,1))
        assert all(any(ts[i-1]>>r&1 and not ts[i-1]&d for i in pairmodel) for r,d in ob)
        return "higher",certificate(g,st,ob,raw,keys,ts,cnf,p2,tri,s)

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None;lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint32),ct.POINTER(ct.c_int)]
    prior={794,792,538,391,263,143,135,133,87,71,59,23,15,11,7,5}
    stats=Counter();strong=[];cl=[];done=0;start=time.monotonic();paircases=[]
    for m in [267]+[i for i in range(1024) if i!=267]:
        if time.monotonic()-start>242:break
        g=seed(m)
        if m in prior or path(g):continue
        ob,raw,ks=instance(g,ROOT);k=ks[0];D=raw[k]
        if not D:continue
        M=tuple(sorted(ob[k][1]));res=[]
        for t in D:
            typ,cert=screen(add(g,t),ROOT+[(M,12)],120);stats[typ]+=1;res.append(typ)
            if typ=="higher":
                strong.append((m,t));print("pair-SAT, triple-bans UNSAT",m,t,cert,flush=True)
            if typ=="pair":paircases.append((m,t,len(cert[0]),cert[1],cert[2]))
        if "undecided" not in res:cl.append(m)
        done+=1
        if done%40==0:print("progress",done,dict(stats),round(time.monotonic()-start,1),flush=True)
    print("first-branch census",done,dict(stats),"verified pair cases",paircases)
    print("higher-order children",strong,"whole masks closed by this screen",cl)
```

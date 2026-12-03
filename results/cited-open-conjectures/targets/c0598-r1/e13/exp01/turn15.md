```python
import ctypes as ct, itertools as I, math, random, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Batch every intrinsically impossible triple in a proposed cover, not just
# the first edge-SAT core. Never promote a rejected cover to a seed closure.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;using W=__uint128_t;using B=unsigned char;
struct Pattern{int a,b,c,e;};
struct DB{
 unordered_map<int,vector<Pattern>> t[3];
 DB(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{if(p[0]>p[7])continue;int pos[8];for(int i=0;i<8;i++)pos[p[i]]=i;
   auto edge=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
   for(int k=5;k<=7;k++){
    int m=0,z=0,A[3]={},e=0;
    for(int i=0;i<k;i++){
     for(int j=i+1;j<k;j++,z++)m|=int(edge(i,j))<<z;
     for(int j=k;j<8;j++)A[j-k]|=int(edge(i,j))<<i;
    }
    z=0;for(int i=k;i<8;i++)for(int j=i+1;j<8;j++,z++)e|=int(edge(i,j))<<z;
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
   for(auto p:it->second){
    U a=0,free=full^S;for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
    for(U x=free;;x=(x-1)&free){out[x|a]=1;if(!x)break;}
   }
  }else{
   array<vector<int>,64> b;
   for(int j=0;j<q;j++){int a=0;for(int i=0;i<k;i++)a|=((t[j]>>ix[i])&1)<<i;b[a].push_back(j);}
   for(auto p:it->second){
    if(k==6)for(int i:b[p.a])for(int j:b[p.b])out[size_t(i)*q+j]|=1<<p.e;
    else if(!b[p.c].empty())for(int i:b[p.a])for(int j:b[p.b])if(i<j){
     B*dst=out+(size_t(i)*q+j)*q;for(int l:b[p.c])if(j<l)dst[l]|=1<<p.e;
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
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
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
    ds=[];arr=[]
    keys=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    for k in keys:
        a=sum(1<<t for t in raw[k])
        if not any(a&b==b for b in arr):ds.append(raw[k]);arr.append(a)
    k=keys[0]
    return ob,ds,(ob[k][1],raw[k])

def fixed(g):
    n=len(g);full=(1<<n)-1;nb=[a|1<<i for i,a in enumerate(g)]
    def dom(c,left,vs):
        if c==full:return vs
        if not left:return None
        r=min(bits(full^c),key=lambda j:nb[j].bit_count())
        seen=[]
        for j in sorted(bits(nb[r]),key=lambda v:-(nb[v]&~c).bit_count()):
            b=c|nb[j]
            if any(not b&~a for a in seen):continue
            seen.append(b);v=dom(b,left-1,vs+(j,))
            if v:return v
    D=dom(0,5,())
    if not D:return ("needs full solver",g)
    D=D+(D[0],)*(5-len(D));bs=[1<<v for v in D];waves=0
    assert not any(all(not nb[v]>>r&1 for v in D) for r in range(n))
    while not all(b==full for b in bs):
        new=[]
        for b in bs:
            a=0
            for j in bits(b):a|=nb[j]
            assert a==full or a!=b
            new.append(a)
        bs=new;waves+=1
    return (sum(math.comb(n-b.bit_count()+4,5) for b in nb),0,D,waves)

def solve(g,st,seedno,budget):
    ob,ds,branch=instance(g,st)
    ts=sorted(set(t for D in ds for t in D));q=len(ts);n=len(g)
    ids={t:i for i,t in enumerate(ts)}
    cnf=[[ids[t]+1 for t in D] for D in ds]
    p2=scan(g,6,ts);aa,bb=np.nonzero(np.triu(p2==3,1))
    hits=[0]*q;quality=[0]*q
    for i,d in enumerate(cnf):
        for v in d:hits[v-1]|=1<<i;quality[v-1]+=256//len(d)
    dl=time.monotonic()+budget;attempts=0;cuts=Counter();rng=random.Random(seedno)
    known=set()
    with Solver(name='m22',bootstrap_with=cnf) as hit:
        for i,j in zip(aa.tolist(),bb.tolist()):hit.add_clause([-i-1,-j-1])
        def block(K):
            key=tuple(sorted(K))
            if key not in known:
                known.add(key);hit.add_clause([-v-1 for v in key]);cuts[len(key)]+=1
        while time.monotonic()<dl:
            if not hit.solve():return "UNSAT-replay-needed",attempts,cuts
            sel=[];bad=set();todo=(1<<len(ds))-1
            noise=([0]*q if attempts%4==0 else [rng.randrange(64) for t in ts])
            while todo:
                ranked=sorted((z for z in range(q) if z not in bad and hits[z]&todo),
                              key=lambda z:-((hits[z]&todo).bit_count()*64+noise[z]))
                for z in ranked:
                    if hit.solve(assumptions=[j+1 for j in sel]+[z+1]):break
                    bad.add(z)
                else:raise AssertionError
                sel.append(z);todo&=~hits[z]
            sel.sort();w=len(sel);A=[ts[z] for z in sel];attempts+=1
            if w+n>=128:return "order-limit",attempts,cuts
            pp=p2[np.ix_(sel,sel)]
            tr=scan(g,5,A)
            # pp=1 forbids absent, pp=2 forbids present. Keep the 8-bit
            # mask of globally consistent settings left for each triple.
            admiss=np.full((w,w,w),255,np.uint8)
            for pair,b0,b1 in ((pp[:,:,None],85,170),(pp[:,None,:],51,204),(pp[None,:,:],15,240)):
                admiss &= np.where(pair==1,b1,np.where(pair==2,b0,255)).astype(np.uint8)
            fail=(admiss&~tr)==0
            x,y,z=np.nonzero(fail)
            badtriples=[(sel[i],sel[j],sel[k]) for i,j,k in zip(x.tolist(),y.tolist(),z.tolist()) if i<j<k]
            if badtriples:
                for K in badtriples:block(K)
                continue
            ev={p:i+1 for i,p in enumerate(I.combinations(range(w),2))}
            guards=[len(ev)+i+1 for i in range(w)]
            with Solver(name="m22") as edge:
                for (i,j),v in ev.items():
                    a=int(pp[i,j]);assert a!=3
                    if a:edge.add_clause([-guards[i],-guards[j],v if a==1 else -v])
                x,y,z=np.nonzero(tr&admiss)
                for i,j,k in zip(x.tolist(),y.tolist(),z.tolist()):
                    assert i<j<k
                    ee=ev[i,j],ev[i,k],ev[j,k]
                    for e in bits(int(tr[i,j,k]&admiss[i,j,k])):
                        edge.add_clause([-guards[i],-guards[j],-guards[k]]+
                                        [-v if e>>l&1 else v for l,v in enumerate(ee)])
                edge.set_phases(list(ev.values()))
                while edge.solve(assumptions=guards):
                    on={v for v in edge.get_model() if v>0}
                    h=g
                    for i,t in enumerate(A):
                        h=add(h,t|sum(1<<(n+j) for j in range(i) if ev[j,i] in on))
                    p=path(h)
                    if p is None:
                        assert all(any(t>>r&1 and not t&d for t in A) for r,d in ob)
                        assert all(h[v]&((1<<n)-1)==g[v] for v in range(n))
                        return "SAT",attempts,(len(h),len(ob),fixed(h))
                    assert check(h,p)
                    ii=tuple(sorted(v-n for v in p if v>=n));assert len(ii)>=4
                    edge.add_clause([-guards[j] for j in ii]+[
                        -ev[k] if ev[k] in on else ev[k] for k in I.combinations(ii,2)])
                    if time.monotonic()>=dl:return "budget",attempts,cuts
                core=edge.get_core()
                for v in core[:]:
                    if v in core and not edge.solve(assumptions=[a for a in core if a!=v]):
                        core=edge.get_core()
                block(sel[guards.index(v)] for v in core)
    return "budget",attempts,cuts

todo=[959,183,191,246,254,269,311,319,359,439,447,487,571,575,627,639,771,781,799,809,811,813,815,827,831,863,883,894,895,911,943,973,1005]
with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None;U=ct.POINTER(ct.c_uint64)
    lib.path.argtypes=[ct.c_int,U,U,ct.POINTER(ct.c_int)]
    start=time.monotonic();failed=[];won=[]
    for m in todo:
        g=seed(m);res=solve(g,ROOT,m,5)
        (won if res[0]=="SAT" else failed).append(m)
        print("root",m,res,flush=True)
    print("new root SAT",won,"still undecided",failed,flush=True)
    for m in [1023,1022,267,31,27,943,959,38,95,511,639,895,255,831]:
        g=seed(m);_,_,(M,D)=instance(g,ROOT)
        for j,a in enumerate(D):
            if time.monotonic()-start>242:break
            st=ROOT+[(tuple(sorted(M)),12)]
            if (m,a)==(267,912):continue
            print("child",m,a,solve(add(g,a),st,m+1009*j,4),flush=True)
        if time.monotonic()-start>242:break
```


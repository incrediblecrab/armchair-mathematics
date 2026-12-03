```python
import ctypes as ct
import itertools as I
import math
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

# Final independent audit: replay every negative one-round root, distinguishing
# incompatible demands from paths that actually need three fresh vertices.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;
bool dfs(const L*g,int v,L av,int d,int*p){
 p[d]=v;if(d==7)return true;
 for(L x=g[v]&av;x;x&=x-1)
  if(dfs(g,__builtin_ctzll(x),av&~g[v],d+1,p))return true;
 return false;
}
extern "C" int path(int n,const L*g,int*p){
 for(int i=0;i<n;i++)if(dfs(g,i,((1ull<<n)-1)^(1ull<<i),0,p))return 1;
 return 0;
}
extern "C" void ones(int n,const L*g,unsigned char*out){
 L h[32];int p[8];
 for(U t=0;t<(1u<<n);t++){
  for(int i=0;i<n;i++)h[i]=g[i]|(L(t>>i&1)<<n);
  h[n]=t;out[t]=!path(n+1,h,p);
 }
}
struct Pat{int a,b,e;};
extern "C" void pairs(int n,const L*g,int q,const U*t,unsigned char*out){
 static unordered_map<int,vector<Pat>> db;
 if(db.empty()){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{if(p[0]>p[7])continue;int pos[8],m=0,z=0,a=0,b=0;
   for(int i=0;i<8;i++)pos[p[i]]=i;
   for(int i=0;i<6;i++){
    for(int j=i+1;j<6;j++,z++)m|=int(abs(pos[i]-pos[j])==1)<<z;
    a|=int(abs(pos[i]-pos[6])==1)<<i;b|=int(abs(pos[i]-pos[7])==1)<<i;
   }
   db[m].push_back({a,b,abs(pos[6]-pos[7])==1});
  }while(next_permutation(p.begin(),p.end()));
 }
 for(U s=63;s<(1u<<n);){
  U S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[6],h=0,m=0,v=0;for(U u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  auto it=db.find(m);if(it==db.end())continue;array<vector<int>,64>B;
  for(int i=0;i<q;i++){int a=0;for(int j=0;j<6;j++)a|=((t[i]>>ix[j])&1)<<j;B[a].push_back(i);}
  for(auto p:it->second)for(int i:B[p.a])for(int j:B[p.b])out[size_t(i)*q+j]|=1<<p.e;
 }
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
    return tuple(p) if lib.path(len(g),np.array(g,np.uint64),p) else None
def check(g,p):
    assert len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def ob(g):
    nb=[x|1<<j for j,x in enumerate(g)];opt=[tuple(bits(a)) for a in nb];out={}
    for C,r in ROOT:
        assert all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for v in M:cov|=nb[v];d|=1<<v
            if not nb[r]&~cov:out.setdefault((r,d),(C,M))
    return out
def raw(g,moves):
    n=len(g);ok=np.empty(1<<n,np.uint8)
    lib.ones(n,np.array(g,np.uint64),ok);ok=ok.tolist()
    ds={}
    for r,d in moves:
        a=((1<<n)-1)^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if ok[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        ds[r,d]=tuple(reversed(ls))
    return ds
def root_replay(g,ds,oblig,keys):
    for k in keys:
        r,d=k;C,M=oblig[k];nb=[v|1<<i for i,v in enumerate(g)]
        assert (C,r) in ROOT and all(nb[v]>>j&1 for v,j in zip(C,M))
        assert not any(all(not nb[v]>>j&1 for v in M) for j in bits(nb[r]))
        D=[]
        for t in range(4096):
            if not(t>>r&1) or t&d:continue
            h=add(g,t);p=path(h)
            if p:check(h,p)
            else:D.append(t)
        assert tuple(D)==ds[k]
    # An explicit exhaustive disjunction proof: for each choice of a
    # representative from each domain show an impossible *distinct* pair.
    blocked={};count=0
    for A in I.product(*(ds[k] for k in keys)):
        T=sorted(set(A));count+=1
        for x,y in I.combinations(T,2):
            if (x,y) not in blocked:
                h=add(g,x);pp=[]
                for e in (0,1):
                    hh=add(h,y|(e<<len(g)));p=path(hh)
                    if p:check(hh,p)
                    pp.append(p)
                blocked[x,y]=all(pp)
            if blocked[x,y]:break
        else:raise AssertionError(("uncovered type selection",A))
    return count
def core(g,ds):
    keys=[];packed=[]
    for k in sorted(ds,key=lambda k:(len(ds[k]),k)):
        b=sum(1<<t for t in ds[k])
        if not any(a&b==a for a in packed):keys.append(k);packed.append(b)
    ts=sorted({t for k in keys for t in ds[k]});q=len(ts);ids={t:i+1 for i,t in enumerate(ts)}
    cnf=[[ids[t] for t in ds[k]] for k in keys];pp=np.zeros((q,q),np.uint8)
    lib.pairs(len(g),np.array(g,np.uint64),q,np.array(ts,np.uint32),pp)
    aa,bb=np.nonzero(np.triu(pp==3,1));guards=[q+i+1 for i in range(len(keys))]
    with Solver(name='m22',bootstrap_with=[c+[-z] for c,z in zip(cnf,guards)]) as s:
        for i,j in zip(aa.tolist(),bb.tolist()):s.add_clause([-i-1,-j-1])
        if s.solve(assumptions=guards):return None
        a=s.get_core()
        for v in a[:]:
            if v in a and not s.solve(assumptions=[x for x in a if x!=v]):a=s.get_core()
        return [keys[i-q-1] for i in sorted(a)]

# Derive a compact reproducible P8-free joint completion from the explicit
# turn-8 mask-1023 model. Minimize only among its 28 available witnesses.
mother=list(map(int,("""859832844418 154753048837 4312039946 8598914068 304093224 877934936144
1027193446304 860372184897 310885076674 603379862980 1032935443400 1097364146128
877934936144 859832844418 550025036032 567909286276 1018864992648 274911527424
1014586491524 1018629776009 824936563456 1018603504528 51539608576 953384174664
957545518180 1027262555537 326451070464 944132429410 1027194873489 547938482017
1026656573344 696256512 929770833988 603359021128 938314930786 1063003175905
56530832384 860909014082 745172581857 478280548065""").split()))
def fixed(g,t):
    # Independent ordered-coordinate product transform. Intersection
    # along each cop axis quantifies over every legal simultaneous move.
    n=len(g);nb=[a|1<<i for i,a in enumerate(g)];ne=[list(bits(x)) for x in nb]
    full=np.uint64((1<<n)-1);b=np.array(nb,np.uint64)
    S=np.full((n,)*t,full,np.uint64)
    for i in range(t):S &= ~b.reshape((1,)*i+(n,)+(1,)*(t-i-1))
    C=np.array(list(I.combinations_with_replacement(range(n),t))).T
    def size(S):return sum(int(x).bit_count() for x in S[tuple(C)])
    hist=[size(S)]
    while hist[-1]:
        B=np.zeros_like(S)
        for j in range(n):
            np.bitwise_or(B,b[j],out=B,where=(S&np.uint64(1<<j))!=0)
        for i in range(t):
            p=B.swapaxes(i,0);new=np.empty_like(p)
            for x,N in enumerate(ne):new[x]=np.bitwise_and.reduce(p[N],axis=0)
            B=new.swapaxes(i,0)
        S &= B
        h=size(S)
        if h==hist[-1]:break
        hist.append(h)
    rows=S[tuple(C)]
    return hist,len(rows),int(np.count_nonzero(rows))
def model_example():
    g=seed(1023);O=ob(g);assert len(O)==1618
    assert path(mother) is None and tuple(x&4095 for x in mother[:12])==g
    for i,a in enumerate(mother):
        assert not a>>i&1 and all(mother[j]>>i&1 for j in bits(a))
    A=[x&4095 for x in mother[12:]]
    cnf=[[(i+1) for i,t in enumerate(A) if t>>r&1 and not t&d] for r,d in O]
    for k in range(len(A)+1):
        extra=CardEnc.atmost(lits=list(range(1,len(A)+1)),bound=k,top_id=len(A))
        with Solver(name="m22",bootstrap_with=cnf+extra.clauses) as s:
            if s.solve():
                on={x for x in s.get_model() if x>0}
                ids=list(range(12))+[12+i for i in range(len(A)) if i+1 in on];break
    G=nx.Graph();G.add_nodes_from(range(len(ids)))
    G.add_edges_from((i,j) for i,j in I.combinations(range(len(ids)),2) if mother[ids[i]]>>ids[j]&1)
    h=[sum(1<<j for j in G[i]) for i in G]
    assert nx.is_connected(G) and not path(h)
    assert all(any(h[j]>>r&1 and not h[j]&d for j in range(12,len(h))) for r,d in O)
    print("1023 joint submodel: n, witnesses, graph6",len(h),k,nx.to_graph6_bytes(G,header=False).decode().strip(),flush=True)
    for t in (1,2,3,4):
        hist,rows,safe=fixed(h,t)
        print("cop fixed point",t,"safe states",hist,"initial rows",rows,"surviving rows",safe,flush=True)
        if not safe:break
    nb=[a|1<<i for i,a in enumerate(h)];full=(1<<len(h))-1
    for t in range(1,6):
        dom=next((D for D in I.combinations(range(len(h)),t)
                  if all(any(nb[v]>>r&1 for v in D) for r in range(len(h)))),None)
        if dom:break
    assert dom
    balls=[1<<i for i in dom];waves=0
    while not all(b==full for b in balls):
        balls=[int(np.bitwise_or.reduce(np.array([nb[v] for v in bits(b)],np.uint64))) for b in balls]
        waves+=1
    print("five-cop zero fixed point: minimum dominating set",dom,
          "empty-row backward waves",waves,"initial safe states",
          sum(math.comb(len(h)-b.bit_count()+4,5) for b in nb),flush=True)

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.path.argtypes=[ct.c_int,P(np.uint64),ct.POINTER(ct.c_int)]
    lib.ones.argtypes=[ct.c_int,P(np.uint64),P(np.uint8)];lib.ones.restype=None
    lib.pairs.argtypes=[ct.c_int,P(np.uint64),ct.c_int,P(np.uint32),P(np.uint8)];lib.pairs.restype=None
    model_example()
    hist=Counter();certs=[]
    for m in range(1024):
        g=seed(m);p=path(g)
        if p:check(g,p);hist["P8"]+=1;continue
        O=ob(g);ds=raw(g,O);empty=next((k for k,d in ds.items() if not d),None)
        if empty is not None:
            assert root_replay(g,ds,O,[empty])==0;hist["empty"]+=1;continue
        K=core(g,ds)
        if K is None:hist["pair-SAT"]+=1;continue
        v=root_replay(g,ds,O,K);hist["pair-UNSAT"]+=1
        certs.append((m,len(K),v))
    print("independent census",dict(hist),"exhaustive root certificates (mask, demands, selections)",certs)
```

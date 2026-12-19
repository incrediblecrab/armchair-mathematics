```python
import ctypes as ct, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# For three selected types, a byte records which of the eight mutual-edge
# settings induce P8 with exactly five named vertices. Compute this for all
# triples in a hitting set before solving for their shared edge variables.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
struct Pat{int a,b,e;};
using T=unordered_map<int,vector<Pat>>;
struct Tables {
 T one,two; unordered_map<int,vector<unsigned char>> three;
 Tables(){
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{
   if(p[0]>p[7])continue; int pos[8];
   for(int i=0;i<8;i++)pos[p[i]]=i;
   auto adj=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
   for(int k=5;k<=7;k++){
    int m=0,z=0,A[3]={},e=0;
    for(int i=0;i<k;i++){
     for(int j=i+1;j<k;j++,z++)m|=int(adj(i,j))<<z;
     for(int j=k;j<8;j++)A[j-k]|=int(adj(i,j))<<i;
    }
    z=0;for(int i=k;i<8;i++)for(int j=i+1;j<8;j++,z++)e|=int(adj(i,j))<<z;
    if(k==5){
     auto&v=three[m];if(v.empty())v.resize(32768);
     v[A[0]|(A[1]<<5)|(A[2]<<10)]|=1<<e;
    }else (k==6?two:one)[m].push_back({A[0],A[1],e});
   }
  }while(next_permutation(p.begin(),p.end()));
 }
};
extern "C" void scan(int n,const uint32_t*g,int k,int q,const uint32_t*t,unsigned char*out){
 static Tables tab;
 uint32_t full=(1u<<n)-1;
 for(uint32_t s=(1u<<k)-1;s<=full;){
  auto S=s,lo=s&-s,nx=s+lo;s=nx+(((nx^s)/lo)>>2);
  int ix[7],h=0,m=0,v=0;for(auto u=S;u;u&=u-1)ix[h++]=__builtin_ctz(u);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,v++)if(g[ix[i]]>>ix[j]&1)m|=1<<v;
  if(k==5){
   auto it=tab.three.find(m);if(it==tab.three.end())continue;
   auto& pat=it->second; vector<int>a(q);
   for(int z=0;z<q;z++)for(int i=0;i<5;i++)a[z]|=((t[z]>>ix[i])&1)<<i;
   int ind=0;for(int i=0;i<q;i++)for(int j=i+1;j<q;j++){
    int prefix=a[i]|(a[j]<<5);
    for(int l=j+1;l<q;l++)out[ind++]|=pat[prefix|(a[l]<<10)];
   }
   continue;
  }
  const auto&tb=k==7?tab.one:tab.two;auto it=tb.find(m);if(it==tb.end())continue;
  if(k==7){
   for(auto p:it->second){uint32_t a=0,free=full^S;
    for(int i=0;i<7;i++)if(p.a>>i&1)a|=1u<<ix[i];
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
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=((tuple(range(5)),6),)+tuple((tuple(j for j in range(6) if j!=i),7+i) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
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
def scan(g,k,ts=()):
    from math import comb
    t=np.array(ts,np.uint32);q=len(t)
    shape={7:1<<len(g),6:(q,q),5:comb(q,3)}[k]
    tab=np.zeros(shape,np.uint8);lib.scan(len(g),np.array(g,np.uint32),k,q,t,tab)
    return tab
def data(g,states):
    n=len(g);nb=[x|1<<i for i,x in enumerate(g)];opt=[tuple(bits(x)) for x in nb];ob={}
    for C,r in states:
        assert all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for j in M:cov|=nb[j];d|=1<<j
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    one=scan(g,7);raw={}
    for r,d in ob:
        a=((1<<n)-1)^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if not one[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(ls))
    ks=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    small=[];sets=[]
    for k in ks:
        b=sum(1<<t for t in raw[k])
        if not any(a&b==a for a in sets):small.append(k);sets.append(b)
    return ob,raw,small

def build(g,ts,edge):
    n=len(g)
    for i,t in enumerate(ts):
        g=add(g,t|sum(1<<(n+j) for j in range(i) if edge(j,i)))
    return g

def test(m,child,seconds):
    g=seed(m);states=ROOT
    if child is not None:
        ob,raw,sm=data(g,states);k=sm[0];a=raw[k][child]
        states=states+((tuple(sorted(ob[k][1])),len(g)),);g=add(g,a)
    ob,raw,sm=data(g,states)
    ts=sorted({t for k in sm for t in raw[k]});q=len(ts);n=len(g)
    ids={t:i for i,t in enumerate(ts)}
    ds=[[ids[t]+1 for t in raw[k]] for k in sm]
    tab=scan(g,6,ts)
    aa,bb=np.nonzero(np.triu(tab==3,1))
    hits=[0]*q
    for i,D in enumerate(ds):
        for v in D:hits[v-1]|=1<<i
    end=time.monotonic()+seconds
    tries=0;sizes=[];stats=Counter();examples=[]
    with Solver(name='m22',bootstrap_with=ds) as hit:
        for i,j in zip(aa.tolist(),bb.tolist()):hit.add_clause([-i-1,-j-1])
        while time.monotonic()<end:
            if not hit.solve():
                return "global UNSAT pending proof",tries,stats,examples
            # Find a compact cover, consulting the full pair-compatible SAT
            # instance whenever a new type is proposed.
            sel=[];bad=set();todo=(1<<len(ds))-1
            while todo:
                ranked=sorted((z for z in range(q) if z not in bad and hits[z]&todo),
                              key=lambda z:-(hits[z]&todo).bit_count())
                for z in ranked:
                    if hit.solve(assumptions=[j+1 for j in sel]+[z+1]):
                        break
                    bad.add(z)
                else:raise AssertionError("extendible partial cover lost")
                sel.append(z);todo&=~hits[z]
            sel.sort();w=len(sel);chosen=[ts[z] for z in sel];sizes.append(w);tries+=1
            tr=scan(g,5,chosen).tolist()
            ev={p:i+1 for i,p in enumerate(I.combinations(range(w),2))}
            guards=[len(ev)+i+1 for i in range(w)]
            with Solver(name="m22") as edge:
                for (i,j),v in ev.items():
                    a=int(tab[sel[i],sel[j]])
                    assert a!=3
                    if a:edge.add_clause([-guards[i],-guards[j],v if a==1 else -v])
                for ijk,mask in zip(I.combinations(range(w),3),tr):
                    if not mask:continue
                    ee=[ev[p] for p in I.combinations(ijk,2)]
                    guard=[-guards[i] for i in ijk]
                    for s in bits(mask):
                        edge.add_clause(guard+[(-v if s>>j&1 else v) for j,v in enumerate(ee)])
                high=0
                while edge.solve(assumptions=guards):
                    on={x for x in edge.get_model() if x>0}
                    h=build(g,chosen,lambda i,j:ev[i,j] in on)
                    p=path(h)
                    if not p:
                        assert all(any(t>>r&1 and not t&d for t in chosen) for r,d in ob)
                        return "P8FREE MODEL",tries,[(n+i,t) for i,t in enumerate(chosen)],list(h),stats
                    ii=sorted(v-n for v in p if v>=n)
                    assert len(ii)>=4
                    guard=[-guards[i] for i in ii]
                    edge.add_clause(guard+[(-ev[z] if ev[z] in on else ev[z]) for z in I.combinations(ii,2)])
                    high+=1
                    if time.monotonic()>=end:
                        return "edge budget",tries,(min(sizes),max(sizes)),high,stats,examples
                core=edge.get_core()
                for v in core[:]:
                    if v in core and not edge.solve(assumptions=[a for a in core if a!=v]):
                        core=edge.get_core()
                ix=sorted(guards.index(v) for v in core)
                assert len(ix)>=3
                stats[len(ix),bool(high)]+=1
                if len(examples)<2:examples.append(tuple(chosen[i] for i in ix))
                hit.add_clause([-sel[i]-1 for i in ix])
    return "budget",tries,(min(sizes),max(sizes)),stats,examples

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"));P=lambda d:np.ctypeslib.ndpointer(dtype=d,flags="C_CONTIGUOUS")
    lib.scan.argtypes=[ct.c_int,P(np.uint32),ct.c_int,ct.c_int,P(np.uint32),P(np.uint8)]
    lib.scan.restype=None
    start=time.monotonic()
    for m,c in [(1023,None),(27,None),(31,None),(1022,None),(563,None),(803,None),
                (38,None),(95,None),(943,None),(1007,None),(1023,0),(31,0),(27,0),
                (959,None),(255,None),(511,None),(127,None),(165,None),(75,None),(975,None)]:
        if time.monotonic()-start>235:break
        print("mask and branch index",m,c,test(m,c,10),flush=True)
```

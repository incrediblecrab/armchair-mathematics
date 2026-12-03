```python
import ctypes as ct
import itertools as I
import shutil, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Independent replay of the four hardest closures. Type bit indices here are
# the actual neighborhood masks. No precomputed labeled-P7 pattern tables.
src=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std;
using B=uint64_t;
int pc(int t){return __builtin_popcount(t);}
int lo(int t){return __builtin_ctz(t);}
int low(int t){return t&-t;}
// Return the endpoint sets of the components if S induces one or two
// paths (including singletons); otherwise return zero.
int paths(int s,const int* g,int* end){
 int k=0;
 for(int rem=s;rem;){
  if(k==2)return 0;
  int seen=0,front=low(rem),ep=0;
  while(front){
   int v=lo(front);front^=1<<v;seen|=1<<v;
   int t=g[v]&s,d=pc(t);
   if(d>2)return 0;
   if(d<2)ep|=1<<v;
   front|=t&~seen;
  }
  if(!ep)return 0;
  end[k++]=ep;rem&=~seen;
 }
 return k;
}
extern "C" void valid(int n,const int* g,B* V){
 int lim=1<<n;
 for(int s=0;s<lim;s++)if(pc(s)==6){
  int ep[2],k=paths(s,g,ep);if(!k)continue;
  for(int m=0;m<lim;m++){
   int u=m&s;
   if(pc(u)!=k||!(u&ep[0])||(k==2&&!(u&ep[1])))continue;
   V[m/64]&=~(B(1)<<(m%64));
  }
 }
}
extern "C" int play(int n,const int* g,const B* pool,B* S){
 int lim=1<<n,nb=lim/64;
 vector<int> types;
 for(int m=0;m<lim;m++)if((pool[m/64]>>(m%64))&1)types.push_back(m);
 vector<B>E(size_t(lim)*nb);
 for(int m:types)memcpy(&E[m*nb],pool,nb*8);
 // In an induced P7 through two adjacent outside vertices, deleting the
 // consecutive pair leaves one or two paths on five old vertices. Each
 // nonempty side must attach at exactly one endpoint, to its own vertex.
 for(int s=0;s<lim;s++)if(pc(s)==5){
  int ep[2],k=paths(s,g,ep);if(!k)continue;
  vector<B> A(nb),B2(nb);
  auto side=[&](int m){
   int u=m&s;
   if(pc(u)==1&&(u&ep[0]))return 1;
   if(k==1)return u==0?2:0;
   return pc(u)==1&&(u&ep[1])?2:0;
  };
  for(int m:types){
   int a=side(m);
   if(a)(a==1?A:B2)[m/64]|=B(1)<<(m%64);
  }
  for(int m:types){
   int a=side(m);if(!a)continue;
   const B* p=(a==1?B2:A).data();B* e=&E[m*nb];
   for(int b=0;b<nb;b++)e[b]&=~p[b];
  }
 }
 vector<int> L(n*n*n*n),ds,off{0},cop;
 auto id=[&](int a,int b,int c,int d){return ((a*n+b)*n+c)*n+d;};
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int t[]={a,b,c,d},j=cop.size();cop.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));
  do{L[id(t[0],t[1],t[2],t[3])]=j;}while(next_permutation(t,t+4));
 }
 int nq=cop.size();
 vector<int> stamp(nq,-1),N(n);
 for(int v=0;v<n;v++)N[v]=g[v]|(1<<v);
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int j=off.size()-1;
  for(int i=N[a];i;i&=i-1)for(int k=N[b];k;k&=k-1)
   for(int l=N[c];l;l&=l-1)for(int u=N[d];u;u&=u-1){
    int q=L[id(lo(i),lo(k),lo(l),lo(u))];
    if(stamp[q]!=j){ds.push_back(q);stamp[q]=j;}
   }
  off.push_back(ds.size());
  for(int w=0;w<nb;w++)S[j*nb+w]&=pool[w];
  for(int m:types)if(m&cop[j])S[j*nb+m/64]&=~(B(1)<<(m%64));
 }
 vector<B>P(nq*nb);
 for(int rd=0;;rd++){
  fill(P.begin(),P.end(),0);
  for(int j=0;j<nq;j++){
   B* p=&P[j*nb];bool done=false;
   for(int w=0;w<nb&&!done;w++)for(B z=S[j*nb+w];z;z&=z-1){
    const B* e=&E[(64*w+__builtin_ctzll(z))*nb];B gap=0;
    for(int k=0;k<nb;k++){p[k]|=e[k];gap|=pool[k]&~p[k];}
    if(!gap){done=true;break;}
   }
  }
  bool change=false;
  for(int j=0;j<nq;j++)for(int w=0;w<nb;w++){
   B& x=S[j*nb+w],y=x;
   for(int k=off[j];y&&k<off[j+1];k++)y&=P[ds[k]*nb+w];
   if(x!=y){x=y;change=true;}
  }
  if(!change)return rd;
 }
}
'''
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def augment(g,m):
    return [a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g)]+[m]

def path(g):
    def dfs(v,free,left):
        return not left or any(dfs(u,free&~g[v],left-1) for u in bits(g[v]&free))
    return any(dfs(v,((1<<len(g))-1)^(1<<v),6) for v in range(len(g)))

Q={n:list(I.combinations_with_replacement(range(n),4)) for n in (10,11)}
ID={n:{c:j for j,c in enumerate(Q[n])} for n in Q}
baseidx=[ID[11][c] for c in Q[10]]

def run(lib,mask,budget):
    tm=time.monotonic()
    g=[0]*10
    def edge(v,w): g[v]|=1<<w;g[w]|=1<<v
    for i in range(5):edge(i,i+1)
    for i in range(4):edge(i,i+6);edge(5,i+6)
    for j,(a,b) in enumerate(I.combinations(range(6,10),2)):
        if mask>>j&1:edge(a,b)
    K=(0,1,2,3)
    req=[(K,5)]+[(tuple(u for u in K if u!=i)+(4,),6+i) for i in K]
    assert not path(g)
    stat=Counter()
    def valid(h):
        n=len(h);a=np.array(h,np.int32);v=np.full(1<<(n-6),np.uint64(2**64-1))
        lib.valid(n,a.ctypes.data,v.ctypes.data)
        return int.from_bytes(v.tobytes(),'little')
    def solve(h,T,init):
        n=len(h);size=1<<(n-3)
        p=np.frombuffer(T.to_bytes(size,'little'),np.uint64)
        out=np.frombuffer(b''.join(s.to_bytes(size,'little') for s in init),np.uint64).copy()
        a=np.array(h,np.int32)
        rd=lib.play(n,a.ctypes.data,p.ctypes.data,out.ctypes.data)
        stat['max strict rounds']=max(stat['max strict rounds'],rd)
        return [int.from_bytes(row.tobytes(),'little') for row in out.reshape(-1,size//8)]
    def obligations(h):
        n=len(h)
        return sorted({(ID[n][tuple(sorted(d))],r) for c,r in req
                       for d in I.product(*(bits(h[i]|(1<<i)) for i in c))})
    V=valid(g);full=(1<<1024)-1
    assert all(bool(V>>m&1) != path(augment(g,m)) for m in range(1024))
    old=[a|(1<<i) for i,a in enumerate(g)]
    col=[sum(1<<m for m in bits(V) if m>>i&1) for i in range(10)]
    obs=obligations(g)
    S=solve(g,V,[V]*len(Q[10]))
    # All local projections M and M+{anchor} are checked independently
    # by the one-outside-vertex test on the 11-vertex induced graph.
    A={t:valid(augment(g,t)) for t in bits(V)}
    compat={t:((a&full)|(a>>1024)) for t,a in A.items()}
    for t in bits(V):
        assert A[t]>>(1024+t)&1
        for u in bits(V):
            assert (compat[t]>>u&1)==(compat[u]>>t&1)
    clauses=[]
    with Solver(name='g4') as sat:
        def add(cl):
            clauses.append(tuple(cl))
            sat.add_clause(clauses[-1])
        def audit_unsat():
            with Solver(name='cadical195',bootstrap_with=clauses) as other:
                assert not other.solve()
        def seedloss(S):
            bad=[(c,r) for c,r in req if not(S[ID[10][c]]>>old[r]&1)]
            empty=[Q[10][j] for j,s in enumerate(S) if not s]
            return bad,empty
        for t in bits(V):
            for u in bits(V&~compat[t]&~((1<<(t+1))-1)): add([-t-1,-u-1])
        for t in old:add([1+t])
        for s in set(S):add([1+t for t in bits(s)])
        W=[{} for _ in S];rev=[None]*1025
        for j,r in obs:
            choices=S[j]&col[r];row=W[j]
            for t in bits(choices):
                if t not in row:
                    row[t]=len(rev);rev.append((j,t));add([-row[t],t+1])
            add([row[t] for t in bits(choices)])
        watched=[(j,sum(1<<t for t in row)) for j,row in enumerate(W) if row]
        known=defaultdict_dict={}
        pool=V
        def drop(t):
            nonlocal pool
            pool&=~(1<<t);add([-t-1]);stat['type exclusions']+=1
        def anchor(t):
            if not sat.solve(assumptions=[t+1]):
                drop(t);return
            ok,pr=sat.propagate(assumptions=[t+1]);assert ok
            F=pool;restr=S.copy()
            for v in pr:
                if -1024<=v<0:F&=~(1<<(-1-v))
                elif v< -1024:
                    j,u=rev[-v];restr[j]&=~(1<<u)
            h=augment(g,t)
            T=A[t]&(F|(F<<1024))
            init=[T]*len(Q[11])
            for j,i in enumerate(baseidx):init[i]=restr[j]|(restr[j]<<1024)
            Z=solve(h,T,init);stat['anchor games']+=1
            if any(not(Z[ID[11][c]]>>(old[r]+(1024 if t>>r&1 else 0))&1) for c,r in req):
                drop(t);return
            L=[(s&full)|(s>>1024) for s in Z]
            cs=set(L)
            for i,r in obligations(h):cs.add(L[i]&col[r])
            if 0 in cs:drop(t);return
            for j,i in enumerate(baseidx):
                if S[j]>>t&1 and not(Z[i]>>(t+1024)&1):
                    S[j]&=~(1<<t);stat['diagonal exclusions']+=1
                    if t in W[j]:add([-W[j][t]])
            for j,tracked in watched:
                no=tracked&S[j]&F&~L[baseidx[j]]
                if not no:continue
                k=(t,j);prior=known.get(k,0)
                for u in bits(no&~prior):add([-t-1,-W[j][u]])
                known[k]=prior|no
            keep=[]
            for z in sorted(cs,key=lambda z:(z.bit_count(),z)):
                if z.bit_count()>26:break
                if not(z>>t&1) and all(w&~z for w in keep):keep.append(z)
            for z in keep:add([-t-1]+[1+u for u in bits(z)])
        for epoch in range(5):
            work=set(bits(pool))
            while work and time.monotonic()-tm<budget:
                if not sat.solve():
                    audit_unsat()
                    print(mask,'CLOSED: necessary CNF UNSAT in Glucose and CaDiCaL',
                          'clauses',len(clauses),'epoch',epoch+1,dict(stat),flush=True);return
                active=set(i-1 for i in sat.get_model() if 1<=i<=1024)
                for t in sorted(work,key=lambda t:(t not in active,compat[t].bit_count(),t))[:8]:
                    anchor(t);work.remove(t)
            S=solve(g,pool,S)
            for j,candidates in watched:
                for t in bits(candidates&~S[j]):add([-W[j][t]])
            bad,empty=seedloss(S)
            if bad or empty:
                print(mask,'CLOSED: global FP','lost required states',bad,
                      'empty cop rows',len(empty),'first three',empty[:3],
                      'surviving types',pool.bit_count(),'epoch',epoch+1,dict(stat),flush=True);return
            if time.monotonic()-tm>=budget:break
        print(mask,'UNRESOLVED on independent replay',dict(stat),flush=True)

with tempfile.TemporaryDirectory() as td:
    f=Path(td)/'replay.cc';p=Path(td)/'replay.so';f.write_text(src)
    subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-O3','-std=c++17',
                    '-shared','-fPIC',str(f),'-o',str(p)],check=True)
    lib=ct.CDLL(str(p))
    lib.valid.argtypes=[ct.c_int]+[ct.c_void_p]*2;lib.valid.restype=None
    lib.play.argtypes=[ct.c_int]+[ct.c_void_p]*3;lib.play.restype=ct.c_int
    for m,sec in [(63,112),(31,39),(55,39),(62,48)]:run(lib,m,sec)
```

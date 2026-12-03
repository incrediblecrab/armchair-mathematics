```python
import ctypes as ct
import itertools as I
import shutil, subprocess, tempfile, time
from collections import defaultdict, Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Exact type game over H+t: the robber type remembers its edge to t.
# Its transitions exclude induced P7s involving t AND both reply vertices.
# Unlike an existence variable, W(C,t) may choose its own representative.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cstring>
using namespace std;
using B=uint64_t;
struct Pattern {int p,q,e;};
extern "C" int game(int n,int nt,const int* adj,const int* masks,
 const int* ptr,const int* pat,const B* pool,B* result){
 int nb=(nt+63)/64;B full=~B(0);
 vector<B> E(size_t(nt)*nb,full);
 // Partition types by their projection onto the five old path vertices.
 int vs[5];
 for(int a=0;a<n;a++)for(int c=a+1;c<n;c++)for(int d=c+1;d<n;d++)
 for(int e=d+1;e<n;e++)for(int f=e+1;f<n;f++){
  vs[0]=a;vs[1]=c;vs[2]=d;vs[3]=e;vs[4]=f;
  int key=0,ix=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,ix++)
    key|=((adj[vs[i]]>>vs[j])&1)<<ix;
  if(ptr[key]==ptr[key+1])continue;
  vector<B> partition(32*nb),bad(32*nb);vector<int> which(nt);
  for(int i=0;i<nt;i++){
   int m=masks[i],p=((m>>a)&1)|(((m>>c)&1)<<1)|(((m>>d)&1)<<2)
                       |(((m>>e)&1)<<3)|(((m>>f)&1)<<4);
   which[i]=p; partition[p*nb+i/64]|=B(1)<<(i%64);
  }
  for(int ii=ptr[key];ii<ptr[key+1];ii++){
   int x=pat[ii]/32,y=pat[ii]%32;
   B *z=&bad[x*nb],*w=&partition[y*nb];
   for(int k=0;k<nb;k++)z[k]|=w[k];
  }
  for(int i=0;i<nt;i++){
   B *p=&E[i*nb],*q=&bad[which[i]*nb];
   for(int k=0;k<nb;k++)p[k]&=~q[k];
  }
 }
 vector<int> Q,L(n*n*n*n);
 auto idx=[&](int a,int b,int c,int d){return ((a*n+b)*n+c)*n+d;};
 vector<vector<int>> N(n);
 for(int v=0;v<n;v++)for(int i=0;i<n;i++)
   if(i==v||(adj[v]&(1<<i)))N[v].push_back(i);
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)
 for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int t[4]={a,b,c,d},j=Q.size();Q.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));
  do{L[idx(t[0],t[1],t[2],t[3])]=j;}while(next_permutation(t,t+4));
 }
 int nq=Q.size();
 vector<int> off{0},dest,stamp(nq,-1);
 vector<B> post(nq*nb),next(nq*nb);
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)
 for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int j=off.size()-1;
  for(int x:N[a])for(int y:N[b])for(int z:N[c])for(int w:N[d]){
   int k=L[idx(x,y,z,w)];
   if(stamp[k]!=j){stamp[k]=j;dest.push_back(k);}
  }
  off.push_back(dest.size());
  for(int i=0;i<nt;i++)if(!(masks[i]&Q[j])&&(pool[i/64]&(B(1)<<(i%64))))
   result[j*nb+i/64]|=B(1)<<(i%64);
 }
 int rounds=0;
 while(true){
  fill(post.begin(),post.end(),0);
  for(int j=0;j<nq;j++){
   B *p=&post[j*nb];
   bool stop=false;
   for(int k=0;k<nb&&!stop;k++)for(B u=result[j*nb+k];u;u&=u-1){
    int i=k*64+__builtin_ctzll(u);B *q=&E[i*nb],missing=0;
    for(int h=0;h<nb;h++){p[h]|=q[h];missing|=pool[h]&~p[h];}
    if(!missing){stop=true;break;}
   }
  }
  bool change=false;
  for(int j=0;j<nq;j++){
   B *s=&result[j*nb],*p=&next[j*nb];
   memcpy(p,s,8*nb);
   for(int i=off[j];i<off[j+1];i++){
    B *q=&post[dest[i]*nb],rem=0;
    for(int k=0;k<nb;k++){p[k]&=q[k];rem|=p[k];}
    if(!rem)break;
   }
   if(memcmp(s,p,nb*8))change=true;
  }
  if(!change)return rounds;
  memcpy(result,next.data(),next.size()*8);rounds++;
 }
}
'''
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def code(g,vs):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(I.combinations(vs,2)))

ONE,TWO=defaultdict(set),defaultdict(set)
for p in I.permutations(range(7)):
    if p[0]>p[-1]:continue
    a=[0]*7
    for v,w in zip(p,p[1:]):a[v]|=1<<w;a[w]|=1<<v
    ONE[code(a,range(6))].add(a[6])
    TWO[code(a,range(5))].add((a[5]&31,a[6]&31,(a[5]>>6)&1))
def ints(s):return np.array(s,dtype=np.int32)
ptr=[0];pat=[]
for k in range(1024):
    pat.extend(32*x+y for x,y,e in sorted(TWO[k]) if e)
    ptr.append(len(pat))
ptr,pat=ints(ptr),ints(pat)
def cols(ms,n):
    return [sum(1<<j for j,t in enumerate(ms) if t>>i&1) for i in range(n)]
def parts(col,vs,live):
    z=[live]
    for v in vs:z=[x&~col[v] for x in z]+[x&col[v] for x in z]
    return z
def packed(x,nb):
    return np.frombuffer(x.to_bytes(8*nb,'little'),dtype=np.uint64)
def run(game,m,budget):
    tm=time.monotonic();g=[0]*10
    def edge(v,w):g[v]|=1<<w;g[w]|=1<<v
    for i in range(5):edge(i,i+1)
    for i in range(4):edge(i,i+6);edge(5,i+6)
    for j,(v,w) in enumerate(I.combinations(range(6,10),2)):
        if m>>j&1:edge(v,w)
    K=(0,1,2,3)
    R=[(K,5)]+[(tuple(v for v in K if v!=i)+(4,),6+i) for i in K]
    col=cols(range(1024),10);live=(1<<1024)-1
    for vs in I.combinations(range(10),6):
        bad=ONE.get(code(g,vs))
        if bad:
            P=parts(col,vs,live)
            for x in bad:live&=~P[x]
    M=list(bits(live));nt=len(M);full=(1<<nt)-1
    col=cols(M,10)
    E=[[full]*nt for _ in range(2)]
    for vs in I.combinations(range(10),5):
        bad=TWO.get(code(g,vs))
        if bad:
            P=parts(col,vs,full);kill=defaultdict(int)
            for x,y,e in bad:kill[x,e]|=P[y]
            for (x,e),z in kill.items():
                for j in bits(P[x]):E[e][j]&=~z
    Q=list(I.combinations_with_replacement(range(10),4))
    ids={c:j for j,c in enumerate(Q)}
    Q1=list(I.combinations_with_replacement(range(11),4))
    ids1={c:j for j,c in enumerate(Q1)}
    old=[M.index(a|(1<<i)) for i,a in enumerate(g)]
    # Only track winning types for the one-move obligations, plus their
    # directly checkable anchored diagonal. Never identify two witnesses
    # of different winning predicates on the same type.
    N=[a|(1<<i) for i,a in enumerate(g)]
    obs=sorted({(ids[tuple(sorted(d))],r) for c,r in R
                 for d in I.product(*(bits(N[i]) for i in c))})
    js=sorted({j for j,r in obs});jid={j:k for k,j in enumerate(js)}
    def wvar(j,t):return nt+1+jid[j]*nt+t
    st=Counter()
    def solvegraph(h,ms,T):
        n=len(h);nb=(len(ms)+63)//64
        out=np.zeros((len(Q) if n==10 else len(Q1),nb),np.uint64)
        arr=(ints(h),ints(ms),ptr,pat,packed(T,nb),out)
        rd=game(n,len(ms),*(a.ctypes.data for a in arr))
        st['maxrounds']=max(st['maxrounds'],rd)
        return [int.from_bytes(a.tobytes(),'little') for a in out]
    S=solvegraph(g,M,full)
    need=[set() for _ in range(nt)]
    with Solver(name='g4') as sat:
        for t in range(nt):
            for u in bits(full&~(E[0][t]|E[1][t])&~((1<<(t+1))-1)):
                sat.add_clause([-1-t,-1-u])
        for t in old:sat.add_clause([1+t])
        for j,r in obs:
            ts=S[j]&col[r]
            sat.add_clause([wvar(j,t) for t in bits(ts)])
            for t in bits(ts):need[t].add(j)
        for t in range(nt):
            for j in need[t]:sat.add_clause([-wvar(j,t),1+t])
        for s in set(S):sat.add_clause([1+t for t in bits(s)])
        rootcols=list(col)
        dead=set()
        def anchor(t):
            nonlocal dead
            ok,pr=sat.propagate(assumptions=[1+t])
            if not ok:
                sat.add_clause([-1-t]);dead.add(t);return
            banned=dead|{-i-1 for i in pr if -nt<=i<0}
            F=full^sum(1<<i for i in banned)
            h=[a|((1<<10) if M[t]>>i&1 else 0) for i,a in enumerate(g)]+[M[t]]
            # Use two aligned blocks for very cheap exact projection back
            # to H. Unattainable signed copies are excluded by the pool.
            ms=M+[u|1024 for u in M]
            T=(E[0][t]&F)|((E[1][t]&F)<<nt)
            A=solvegraph(h,ms,T)
            oldrow=[ids1[c] for c in Q]
            for c,r in R:
                tr=old[r]+(nt if M[t]>>r&1 else 0)
                if not A[ids1[c]]>>tr&1:
                    sat.add_clause([-1-t]);dead.add(t);return
            # The true twin of t sees t itself.
            for j in tuple(need[t]):
                if not A[oldrow[j]]>>(nt+t)&1:
                    sat.add_clause([-wvar(j,t)])
                    need[t].remove(j);st['diagonal win exclusions']+=1
            L=[(s&full)|(s>>nt) for s in A]
            cs=set(L)
            for c,r in R:
                for d in I.product(*(bits(h[i]|(1<<i)) for i in c)):
                    cs.add(L[ids1[tuple(sorted(d))]]&rootcols[r])
            if 0 in cs:
                sat.add_clause([-1-t]);dead.add(t);return
            kept=[]
            for z in sorted(cs,key=int.bit_count):
                if z.bit_count()>30:break
                if (z>>t&1) or any(not(w&~z) for w in kept):continue
                kept.append(z)
            for z in kept:sat.add_clause([-1-t]+[1+v for v in bits(z)])
            st['conditional clauses']+=len(kept)
        tested=set()
        while time.monotonic()-tm<budget:
            if not sat.solve():
                print(m,'CLOSED: exact single-anchor type games UNSAT',dict(st),
                      'dead',len(dead),'tested',len(tested),flush=True);return
            yes={i for i in sat.get_model() if 0<i<=nt}
            choices=sorted((t for t in range(nt) if t not in tested),
                           key=lambda t:(1+t not in yes,(E[0][t]|E[1][t]).bit_count(),t))
            if not choices:break
            for t in choices[:10]:
                anchor(t);tested.add(t)
            if len(tested)%100==0:print(m,'tested',len(tested),'dead',len(dead),dict(st),flush=True)
        status='UNRESOLVED' if sat.solve() else 'CLOSED: anchor implications UNSAT'
        print(m,status,'tested',len(tested),'dead',len(dead),dict(st),
              'seconds',round(time.monotonic()-tm,2),flush=True)

# Mask 31 and mask 55 are equivalent as MARKED seeds: reverse 0..4,
# swap 5 and 6, and exchange 7 and 9 (8 fixed). The five requirements
# are permuted, so either complete closure would cover the other too.
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/'g.cc';lib=Path(td)/'g.so';f.write_text(cpp)
    subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-O3','-std=c++17',
                    '-shared','-fPIC',str(f),'-o',str(lib)],check=True)
    game=ct.CDLL(str(lib)).game
    game.argtypes=[ct.c_int]*2+[ct.c_void_p]*6;game.restype=ct.c_int
    for m in (31,63):run(game,m,120)
```

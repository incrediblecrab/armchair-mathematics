```python
import ctypes as ct
import itertools as I
import shutil, subprocess, tempfile, time
from collections import defaultdict, Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Feed the previous single-anchor games back into one another. If no
# winning representative of t can survive at an old cop tuple C when
# that very representative is made an anchor, delete t from W(C)
# globally. If t merely exists, its anchored game also gives conditional
# exclusions for winning representatives of every OTHER type.
cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std;
using B=uint64_t;
extern "C" int fp(int n,int nt,const int* adj,const int* ms,
 const int* ptr,const int* pat,const B* pool,B* s){
 int nb=(nt+63)/64;
 vector<B> E(size_t(nt)*nb,~B(0));
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
 for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++){
  int v[]={a,b,c,d,e},key=0,ix=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,ix++)
   key|=((adj[v[i]]>>v[j])&1)<<ix;
  if(ptr[key]==ptr[key+1])continue;
  vector<B> part(32*nb),bad(32*nb);vector<int> which(nt);
  for(int i=0;i<nt;i++){
   int m=ms[i],p=((m>>a)&1)|(((m>>b)&1)<<1)|(((m>>c)&1)<<2)
                         |(((m>>d)&1)<<3)|(((m>>e)&1)<<4);
   which[i]=p;part[p*nb+i/64]|=B(1)<<(i%64);
  }
  for(int i=ptr[key];i<ptr[key+1];i++){
   const B* p=&part[(pat[i]%32)*nb];B* q=&bad[(pat[i]/32)*nb];
   for(int k=0;k<nb;k++)q[k]|=p[k];
  }
  for(int i=0;i<nt;i++){
   B* p=&E[i*nb];const B* q=&bad[which[i]*nb];
   for(int k=0;k<nb;k++)p[k]&=~q[k];
  }
 }
 vector<int> L(n*n*n*n),Q;
 auto idx=[&](int a,int b,int c,int d){return ((a*n+b)*n+c)*n+d;};
 vector<vector<int>> N(n);
 for(int v=0;v<n;v++)for(int i=0;i<n;i++)
  if(i==v||(adj[v]&(1<<i)))N[v].push_back(i);
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)
 for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int t[]={a,b,c,d},j=Q.size();Q.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));
  do{L[idx(t[0],t[1],t[2],t[3])]=j;}while(next_permutation(t,t+4));
 }
 int nq=Q.size();vector<int> off{0},dest,stamp(nq,-1);
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)
 for(int c=b;c<n;c++)for(int d=c;d<n;d++){
  int j=off.size()-1;
  for(int x:N[a])for(int y:N[b])for(int z:N[c])for(int w:N[d]){
   int k=L[idx(x,y,z,w)];
   if(stamp[k]!=j){stamp[k]=j;dest.push_back(k);}
  }
  off.push_back(dest.size());
  for(int k=0;k<nb;k++)s[j*nb+k]&=pool[k];
  for(int i=0;i<nt;i++)if(ms[i]&Q[j])s[j*nb+i/64]&=~(B(1)<<(i%64));
 }
 vector<B> post(nq*nb),next(nq*nb);
 for(int rounds=0;;rounds++){
  fill(post.begin(),post.end(),0);
  for(int j=0;j<nq;j++){
   B* p=&post[j*nb];bool done=false;
   for(int k=0;k<nb&&!done;k++)for(B u=s[j*nb+k];u;u&=u-1){
    const B* q=&E[(k*64+__builtin_ctzll(u))*nb];B missing=0;
    for(int h=0;h<nb;h++){p[h]|=q[h];missing|=pool[h]&~p[h];}
    if(!missing){done=true;break;}
   }
  }
  bool change=false;
  for(int j=0;j<nq;j++){
   const B* a=&s[j*nb];B* b=&next[j*nb];memcpy(b,a,8*nb);
   for(int i=off[j];i<off[j+1];i++){
    const B* q=&post[dest[i]*nb];B rem=0;
    for(int k=0;k<nb;k++){b[k]&=q[k];rem|=b[k];}
    if(!rem)break;
   }
   if(memcmp(a,b,nb*8))change=true;
  }
  if(!change)return rounds;
  memcpy(s,next.data(),next.size()*8);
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
def ints(x):return np.array(x,np.int32)
ptr=[0];pat=[]
for k in range(1024):
    pat.extend(32*x+y for x,y,e in sorted(TWO[k]) if e)
    ptr.append(len(pat))
ptr,pat=ints(ptr),ints(pat)
def cols(ms):
    return [sum(1<<j for j,t in enumerate(ms) if t>>i&1) for i in range(10)]
def parts(col,vs,live):
    z=[live]
    for v in vs:z=[x&~col[v] for x in z]+[x&col[v] for x in z]
    return z
def pack(rows,nb):
    return np.frombuffer(b''.join(x.to_bytes(8*nb,'little') for x in rows),np.uint64).copy()

def run(fp,m,budget):
    tm=time.monotonic();g=[0]*10
    def edge(v,w):g[v]|=1<<w;g[w]|=1<<v
    for i in range(5):edge(i,i+1)
    for i in range(4):edge(i,i+6);edge(5,i+6)
    for j,(v,w) in enumerate(I.combinations(range(6,10),2)):
        if m>>j&1:edge(v,w)
    K=(0,1,2,3)
    R=[(K,5)]+[(tuple(v for v in K if v!=i)+(4,),6+i) for i in K]
    col=cols(range(1024));live=(1<<1024)-1
    for vs in I.combinations(range(10),6):
        bad=ONE.get(code(g,vs))
        if bad:
            P=parts(col,vs,live)
            for x in bad:live&=~P[x]
    M=list(bits(live));nt=len(M);full=(1<<nt)-1
    col=cols(M);E=[[full]*nt for _ in range(2)]
    for vs in I.combinations(range(10),5):
        bad=TWO.get(code(g,vs))
        if bad:
            P=parts(col,vs,full);kill=defaultdict(int)
            for x,y,e in bad:kill[x,e]|=P[y]
            for (x,e),z in kill.items():
                for j in bits(P[x]):E[e][j]&=~z
    Q=list(I.combinations_with_replacement(range(10),4))
    A=list(I.combinations_with_replacement(range(11),4))
    ids={c:j for j,c in enumerate(Q)};aid={c:j for j,c in enumerate(A)}
    rows=[aid[c] for c in Q];back={i:j for j,i in enumerate(rows)}
    N=[a|(1<<i) for i,a in enumerate(g)]
    old=[M.index(a) for a in N]
    obs=sorted({(ids[tuple(sorted(d))],r) for c,r in R
                 for d in I.product(*(bits(N[i]) for i in c))})
    stat=Counter()
    def solve(h,ms,T,init):
        nb=(len(ms)+63)//64
        out=pack(init,nb).reshape(len(init),nb)
        arr=(ints(h),ints(ms),ptr,pat,pack([T],nb),out)
        rd=fp(len(h),len(ms),*(x.ctypes.data for x in arr))
        stat['max rounds']=max(stat['max rounds'],rd)
        return [int.from_bytes(x.tobytes(),'little') for x in out]
    S=solve(g,M,full,[full]*len(Q))
    signed=M+[u|1024 for u in M]
    W=[{} for _ in Q]
    with Solver(name='g4') as sat:
        for i in range(nt):
            for j in bits(full&~(E[0][i]|E[1][i])&~((1<<(i+1))-1)):
                sat.add_clause([-i-1,-j-1])
        for t in old:sat.add_clause([t+1])
        iv=[None]*(nt+1)
        for j,r in obs:
            row=W[j];z=S[j]&col[r]
            for u in bits(z):
                if u not in row:
                    row[u]=len(iv);iv.append((j,u));sat.add_clause([-row[u],1+u])
            sat.add_clause([row[u] for u in bits(z)])
        watched=[(j,row) for j,row in enumerate(W) if row]
        watchmask={j:sum(1<<u for u in row) for j,row in watched}
        for z in set(S):sat.add_clause([1+u for u in bits(z)])
        pool=full
        cond=[{} for _ in M]
        def remove(t):
            nonlocal pool
            pool &= ~(1<<t)
            sat.add_clause([-1-t])
            stat['impossible types']+=1
        def anchor(t):
            nonlocal S
            if not sat.solve(assumptions=[t+1]):
                remove(t);return
            ok,pr=sat.propagate(assumptions=[t+1])
            assert ok
            F=pool
            restrict=S.copy()
            for v in pr:
                if -nt<=v<0:F&=~(1<<(-1-v))
                elif v < -nt:
                    j,u=iv[-v]
                    restrict[j]&=~(1<<u)
            h=[a|((1<<10) if M[t]>>i&1 else 0) for i,a in enumerate(g)]+[M[t]]
            T=(E[0][t]&F)|((E[1][t]&F)<<nt)
            init=[T]*len(A)
            for j,i in enumerate(rows):init[i]=restrict[j]|(restrict[j]<<nt)
            X=solve(h,signed,T,init);stat['anchor games']+=1
            if any(not(X[aid[c]]>>(old[r]+(nt if M[t]>>r&1 else 0))&1) for c,r in R):
                remove(t);return
            L=[(s&full)|(s>>nt) for s in X]
            cs=set(L)
            for c,r in R:
                for d in I.product(*(bits(h[i]|(1<<i)) for i in c)):
                    cs.add(L[aid[tuple(sorted(d))]]&col[r])
            if 0 in cs:remove(t);return
            bt=1<<t
            for j,i in enumerate(rows):
                if S[j]&bt and not(X[i]>>(nt+t)&1):
                    S[j]^=bt;stat['global W deletions']+=1
                    if t in W[j]:sat.add_clause([-W[j][t]])
            for j,row in watched:
                no=watchmask[j]&S[j]&F&~L[rows[j]]
                before=cond[t].get(j,0)
                for u in bits(no&~before):
                    sat.add_clause([-1-t,-row[u]])
                    stat['conditional W exclusions']+=1
                if no:cond[t][j]=before|no
            kept=[]
            for z in sorted(cs,key=int.bit_count):
                if z.bit_count()>26:break
                if not(z&bt) and all(w&~z for w in kept):kept.append(z)
            for z in kept:sat.add_clause([-1-t]+[1+u for u in bits(z)])
            stat['conditional pool clauses']+=len(kept)
        epoch=0
        while time.monotonic()-tm<budget:
            epoch+=1;todo=set(bits(pool));oldpool=pool;ns=sum(s.bit_count() for s in S)
            base=stat['conditional W exclusions']
            while todo and time.monotonic()-tm<budget:
                if not sat.solve():
                    print(m,'CLOSED: UNSAT',dict(stat),'epoch',epoch,'sec',round(time.monotonic()-tm,2),flush=True)
                    return
                yes={i for i in sat.get_model() if 0<i<=nt}
                take=sorted(todo,key=lambda t:(1+t not in yes,(E[0][t]|E[1][t]).bit_count(),t))[:8]
                for t in take:
                    anchor(t);todo.remove(t)
                    if time.monotonic()-tm>=budget:break
            if not sat.solve():
                print(m,'CLOSED: UNSAT',dict(stat),'epoch',epoch,'sec',round(time.monotonic()-tm,2),flush=True)
                return
            S=solve(g,M,pool,S)
            for j,row in watched:
                for u in bits(watchmask[j]&~S[j]):sat.add_clause([-row[u]])
            if any(not(S[ids[c]]>>old[r]&1) for c,r in R) or any(not s for s in S):
                print(m,'CLOSED: global type fixed point',dict(stat),flush=True);return
            print(m,'epoch',epoch,'pool',pool.bit_count(),'remaining root states',
                  sum(s.bit_count() for s in S),'untested',len(todo),dict(stat),flush=True)
            if pool==oldpool and ns==sum(s.bit_count() for s in S) and base==stat['conditional W exclusions']:
                break
        print(m,'UNRESOLVED; no robber certificate',flush=True)

with tempfile.TemporaryDirectory() as td:
    f=Path(td)/'fp.cc';lib=Path(td)/'fp.so';f.write_text(cpp)
    subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-O3','-std=c++17',
                    '-shared','-fPIC',str(f),'-o',str(lib)],check=True)
    fp=ct.CDLL(str(lib)).fp
    fp.argtypes=[ct.c_int]*2+[ct.c_void_p]*6;fp.restype=ct.c_int
    for m,sec in [(63,140),(31,31),(55,31),(62,31)]:
        run(fp,m,sec)
```

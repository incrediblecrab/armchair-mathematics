```python
import ctypes as ct
import itertools as I
import shutil
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Condition on each possible outside vertex t actually being present.
# All four cops can now play indefinitely on H+t, not just take one
# mixed move. Robber types are still projected onto H; forgetting the
# edge to t when no cop occupies t only helps the robber.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cstring>
using namespace std;
using W=uint64_t;
extern "C" int fp(int nt,int nb,int nq,const W* E,const W* safe,
 const W* pool,const int* offsets,const int* dest,W* out){
 int sz=nq*nb;
 vector<W> post(sz),next(sz);
 for(int j=0;j<sz;j++)out[j]=safe[j]&pool[j%nb];
 int rnd=0;
 while(true){
  fill(post.begin(),post.end(),0);
  for(int d=0;d<nq;d++){
   W *p=&post[d*nb];
   bool full=false;
   for(int k=0;k<nb&&!full;k++){
    W v=out[d*nb+k];
    while(v){
     int t=k*64+__builtin_ctzll(v);
     const W* row=&E[t*nb];
     W missing=0;
     for(int b=0;b<nb;b++){p[b]|=row[b];missing|=pool[b]&~p[b];}
     if(!missing){full=true;break;}
     v&=v-1;
    }
   }
  }
  bool change=false;
  for(int j=0;j<nq;j++){
   W* p=&next[j*nb];const W* s=&out[j*nb];
   memcpy(p,s,nb*sizeof(W));
   for(int k=offsets[j];k<offsets[j+1];k++){
    const W* d=&post[dest[k]*nb];W rem=0;
    for(int b=0;b<nb;b++){p[b]&=d[b];rem|=p[b];}
    if(!rem)break;
   }
   if(memcmp(s,p,nb*sizeof(W)))change=true;
  }
  if(!change)return rnd;
  memcpy(out,next.data(),sz*sizeof(W));rnd++;
 }
}
'''
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def enc(G,vs):
    return sum(((G[v]>>w)&1)<<i for i,(v,w) in enumerate(I.combinations(vs,2)))

ONE,TWO=defaultdict(set),defaultdict(set)
for p in I.permutations(range(7)):
    if p[0]>p[-1]:continue
    G=[0]*7
    for v,w in zip(p,p[1:]):G[v]|=1<<w;G[w]|=1<<v
    ONE[enc(G,range(6))].add(G[6])
    TWO[enc(G,range(5))].add((G[5]&31,G[6]&31,(G[5]>>6)&1))

def cols(ms,n):
    return [sum(1<<j for j,t in enumerate(ms) if t>>i&1) for i in range(n)]
def parts(col,vs,live):
    z=[live]
    for i in vs:z=[x&~col[i] for x in z]+[x&col[i] for x in z]
    return z
def packed(seq,nb):
    return np.frombuffer(b''.join(int(s).to_bytes(8*nb,'little') for s in seq),
                         dtype=np.uint64).copy()
def seed(m):
    G=[0]*10
    def edge(v,w):G[v]|=1<<w;G[w]|=1<<v
    for i in range(5):edge(i,i+1)
    for i in range(4):edge(i,i+6);edge(5,i+6)
    for i,(v,w) in enumerate(I.combinations(range(6,10),2)):
        if m>>i&1:edge(v,w)
    K=(0,1,2,3)
    return G,[(K,5)]+[(tuple(v for v in K if v!=i)+(4,),6+i) for i in K]

def run(fp,m,budget):
    tm=time.monotonic()
    G,R=seed(m)
    n=len(G)
    col=cols(range(1<<n),n);live=(1<<(1<<n))-1
    for vs in I.combinations(range(n),6):
        bad=ONE.get(enc(G,vs))
        if bad:
            P=parts(col,vs,live)
            for x in bad:live&=~P[x]
    M=list(bits(live));nt=len(M);nb=(nt+63)//64;full=(1<<nt)-1
    col=cols(M,n)
    E=[[full]*nt for _ in range(2)]
    for vs in I.combinations(range(n),5):
        bad=TWO.get(enc(G,vs))
        if bad:
            P=parts(col,vs,full);kill=defaultdict(int)
            for t,u,e in bad:
                if P[t]:kill[t,e]|=P[u]
            for (t,e),z in kill.items():
                for j in bits(P[t]):E[e][j]&=~z
    jumps=packed(E[1],nb)
    compat=[a|b for a,b in zip(*E)]
    N=[v|(1<<i) for i,v in enumerate(G)]
    old=[M.index(a) for a in N]
    Q=list(I.combinations_with_replacement(range(n+1),4))
    ids={c:j for j,c in enumerate(Q)};nq=len(Q)
    # Tensorized cop moves in C++-compatible CSR, cheaply specialized for
    # t via labeled destinations. Four identical cops may share a vertex.
    grid=np.empty((n+1,)*4,np.int32)
    for j,c in enumerate(Q):
        for d in set(I.permutations(c)):grid[d]=j
    # Precompute which changes to/from t are required for every possible
    # simultaneous move. Generate legal edge lists on the fly by 4 small
    # Boolean adjacency matrices and a (sorted) multiset matching.
    coords=np.array(Q,np.intp)
    perms=list(I.permutations(range(4)))
    # Base tuples have up to 24 different bijections. Encode each move by
    # the inclusion-minimal masks required of t. Construct once per root.
    links=defaultdict(list)
    allN=[a|(1<<n) for a in N]+[(1<<(n+1))-1]
    for j,c in enumerate(Q):
        opt=defaultdict(set)
        for d in I.product(*(bits(allN[i]) for i in c)):
            need=0
            for v,w in zip(c,d):
                if v==n and w<n:need|=1<<w
                if w==n and v<n:need|=1<<v
            opt[int(grid[d])].add(need)
        for k,ls in opt.items():
            for z in ls:
                if not any(w!=z and w&~z==0 for w in ls):
                    links[z].append(j*nq+k)
    links={z:np.array(ls,dtype=np.int32) for z,ls in links.items()}
    edgegrid=np.zeros(nq*nq,dtype=np.uint8)
    base=links.pop(0)
    occ=[any(i==n for i in c) for c in Q]
    safe0=[full for _ in Q]
    for k,c in enumerate(Q):
        for v in c:
            if v<n:safe0[k]&=~col[v]
    basewords=packed(safe0,nb).reshape(nq,nb)
    indices=np.flatnonzero(occ)
    rid=[(ids[c],r) for c,r in R]
    pool=full
    with Solver(name='cadical195') as sat:
        for i in range(nt):
            for j in bits((full^compat[i])&~((1<<(i+1))-1)):
                sat.add_clause([-1-i,-1-j])
        for t in old:sat.add_clause([1+t])
        def solve(t,T):
            edgegrid.fill(0);edgegrid[base]=1
            u=M[t] if t>=0 else 0
            for need,ix in links.items():
                if not need&~u:edgegrid[ix]=1
            # t<0 is a spare isolated cop vertex; don't use its states as
            # obligations. No move from an old tuple can reach it.
            jj,dd=np.nonzero(edgegrid.reshape(nq,nq))
            dd=np.ascontiguousarray(dd,np.int32)
            offsets=np.zeros(nq+1,np.int32)
            offsets[1:]=np.cumsum(np.bincount(jj,minlength=nq))
            safe=basewords.copy()
            if t>=0:safe[indices]&=packed([E[0][t]],nb)
            p=packed([T],nb);out=np.empty_like(safe)
            arr=(jumps,safe,p,offsets,dd,out)
            rd=fp(nt,nb,nq,*(a.ctypes.data for a in arr))
            s=[int.from_bytes(row.tobytes(),'little') for row in out]
            if any(not(s[j]>>old[r]&1) for j,r in rid):return None,rd
            clauses=set(s if t>=0 else [s[j] for j in range(nq) if not occ[j]])
            for j,r in rid:
                for k in dd[offsets[j]:offsets[j+1]]:
                    clauses.add(s[int(k)]&col[r])
            if 0 in clauses:return None,rd
            return clauses,rd

        def insert(cs,t,lim):
            if cs is None:
                sat.add_clause([] if t<0 else [-1-t]);return 1
            kept=[]
            for z in sorted(cs,key=int.bit_count):
                if z.bit_count()>lim:break
                if t>=0 and z>>t&1:continue
                if any(not(w&~z) for w in kept):continue
                kept.append(z)
            for z in kept:sat.add_clause(([] if t<0 else [-1-t])+[1+v for v in bits(z)])
            return len(kept)

        cs,rd=solve(-1,pool)
        insert(cs,-1,nt)
        tests=cuts=dead=0
        # Always test the types actually required by the current SAT model
        # first. An unsatisfiable necessary pool closes this whole mask.
        done=set()
        while time.monotonic()-tm<budget:
            if not sat.solve():
                print(m,'CLOSED: anchored type-game UNSAT','tested',tests,
                      'conditionally impossible',dead,'clauses',cuts,flush=True)
                return
            yes={v for v in sat.get_model() if v>0}
            choices=sorted((t for t in bits(pool) if t not in done),
                           key=lambda t:(1+t not in yes,compat[t].bit_count(),M[t].bit_count(),t))
            if not choices:break
            for t in choices[:12]:
                cs,rd=solve(t,pool&compat[t])
                cuts+=insert(cs,t,24)
                if cs is None:
                    dead+=1;pool&=~(1<<t)
                tests+=1;done.add(t)
            if tests%60==0:
                print(m,'anchored',tests,'dead',dead,'cuts',cuts,'seconds',round(time.monotonic()-tm,1),flush=True)
        status='CLOSED: anchored UNSAT' if not sat.solve() else 'UNRESOLVED'
        print(m,status,'tested',tests,'of',nt,'impossible',dead,'clauses',cuts,
              'seconds',round(time.monotonic()-tm,1),flush=True)

with tempfile.TemporaryDirectory() as td:
    src=Path(td)/'fp.cc';lib=Path(td)/'fp.so';src.write_text(cpp)
    subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-O3','-std=c++17',
                    '-shared','-fPIC',str(src),'-o',str(lib)],check=True)
    fp=ct.CDLL(str(lib)).fp
    fp.argtypes=[ct.c_int]*3+[ct.c_void_p]*6;fp.restype=ct.c_int
    for m in (31,55,63):run(fp,m,78)
```

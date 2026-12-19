```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import ctypes as ct
import subprocess
import numpy as np

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(H):
    A=list(H)
    for j,z in enumerate(H):
        for i in bits(z): A[i]|=1<<j
    return A

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        if k==4 and not edge(4,5): continue
        s=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        F.setdefault(s,set()).add(t)
    return F
F5,F4=templates(5),templates(4)
OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]
MULTI=[s for s in range(1,16) if s.bit_count()>1]
cat={s:1<<i for i,s in enumerate(MULTI)}
ALL=(1<<11)-1
D4=[tuple((s+h*j)%4 for j in range(4)) for s in range(4) for h in (1,-1)]
def seed(d,suffix):
    return (0,1,2+(d&1),5+(d&2),1,18)+tuple(suffix)
def req(H):
    return [(OM[min(i,3)],4+i) for i in range(len(H)-4)]

# Split on whether four winning private vertices, one in each color,
# induce a K4. In the affirmative branch that very K4 serves as a seed
# in *every* rooting. Otherwise use turn 8's 20 remaining root patterns.
NO={
 0:[(52,56),(20,24,40),(20,120,40),(52,56,56),(20,24,104),
    (52,56,104),(20,120,120),(52,56,184),(20,120,248)],
 1:[],2:[],
 3:[(52,56),(52,56,56),(52,88,56),(20,24,104),(52,56,104),
    (52,88,104),(20,120,104),(20,24,120),(20,120,120),
    (52,56,184),(20,120,248)]}
assert sum(map(len,NO.values()))==20

csrc=r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
void run(int nv,int nc,int w,int nq,int nr,const uint64_t*N,
 const uint64_t*safe,const int*off,const int*mv,const int*cat,
 const int*req,const int*queries,unsigned char*out){
 size_t sz=(size_t)nc*w*sizeof(uint64_t);
 uint64_t *a=malloc(sz),*b=malloc(sz),*u=malloc(sz),*allow=malloc(w*sizeof(uint64_t));
 if(!a||!b||!u||!allow) abort();
 for(int q=0;q<nq;q++){
  memset(allow,0,w*sizeof(uint64_t));
  for(int v=0;v<nv;v++) if(!cat[v]||(cat[v]&queries[q]))
   allow[v/64]|=UINT64_C(1)<<(v%64);
  for(int i=0;i<nc;i++) for(int j=0;j<w;j++) a[i*w+j]=safe[i*w+j]&allow[j];
  out[q]=0;
  for(;;){
   int ok=1;
   for(int k=0;k<nr;k++){
    int c=req[2*k],r=req[2*k+1];
    if(!((a[c*w+r/64]>>(r%64))&1)){ok=0;break;}
   }
   if(!ok) break;
   memset(u,0,sz);
   for(int c=0;c<nc;c++) for(int j=0;j<w;j++){
    uint64_t z=a[c*w+j];
    while(z){
     int v=j*64+__builtin_ctzll(z);
     for(int l=0;l<w;l++) u[c*w+l]|=N[v*w+l];
     z&=z-1;
    }
   }
   int changed=0;
   for(int c=0;c<nc;c++) for(int j=0;j<w;j++){
    uint64_t z=a[c*w+j];
    for(int k=off[c];z&&k<off[c+1];k++) z&=u[mv[k]*w+j];
    b[c*w+j]=z; changed|=(z!=a[c*w+j]);
   }
   if(!changed){out[q]=1;break;}
   uint64_t *tmp=a;a=b;b=tmp;
  }
 }
 free(a);free(b);free(u);free(allow);
}
'''

class Arena:
    def __init__(self,H,R,norain):
        A=adj(H); n=len(H); U=(1<<(1<<n))-1
        cols=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        def pat(I,U,cols):
            q=[U]
            for i in I: q=[z&~cols[i] for z in q]+[z&cols[i] for z in q]
            return q
        def sig(I):
            return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if A[i]>>j&1)
        legal=cols[0]|cols[1]|cols[2]|cols[3]
        for I in combinations(range(n),5):
            f=F5.get(sig(I))
            if f:
                q=pat(I,legal,cols)
                for x, in f: legal&=~q[x]
        T=self.T=list(bits(legal)); E=(1<<len(T))-1
        cols=[sum(1<<j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
        bans={}
        for I in combinations(range(n),4):
            f=F4.get(sig(I))
            if f:
                q=pat(I,E,cols)
                for x,y in f:
                    if q[x] and q[y]: bans[q[x]]=bans.get(q[x],0)|q[y]
        bad=[0]*len(T)
        for u,v in bans.items():
            for j in bits(u): bad[j]|=v
        h=[v|(1<<i) for i,v in enumerate(A)]
        N=[v|(z<<n) for v,z in zip(h,cols)]+[v|((E^z)<<n) for v,z in zip(T,bad)]
        C=list(combinations_with_replacement(range(n),3)); ix={c:j for j,c in enumerate(C)}
        step=[list(bits(z)) for z in h]
        M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])}) for i,j,k in C]
        U=(1<<len(N))-1
        safe=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
        if norain:
            # At an omission, a robber adjacent to a marked triangle of
            # winning privates of the other three colors cannot itself win.
            for o in range(4):
                for vs in product(*[[r for c,r in R if c==OM[i]] for i in range(4) if i!=o]):
                    if all(A[v]>>u&1 for u,v in combinations(vs,2)):
                        z=U
                        for v in vs: z&=N[v]
                        safe[ix[OM[o]]]&=~z
        self.nv=len(N); self.nc=len(C); self.w=(len(N)+63)//64
        def pack(L):
            return np.frombuffer(b''.join(z.to_bytes(8*self.w,'little') for z in L),dtype='<u8')
        self.arr=[pack(N),pack(safe),
                  np.array([0]+list(np.cumsum(list(map(len,M)))),dtype='i4'),
                  np.array(sum((list(g) for g in M),[]),dtype='i4'),
                  np.array([0]*n+[cat.get(t&15,0) for t in T],dtype='i4'),
                  np.array([(ix[c],r) for c,r in R],dtype='i4')]
        self.nr=len(R)

    def test(self,qs):
        qs=np.ascontiguousarray(qs,dtype='i4')
        out=np.zeros(len(qs),dtype='u1')
        if len(qs):
            lib.run(self.nv,self.nc,self.w,len(qs),self.nr,
                    *[a.ctypes.data for a in self.arr+[qs,out]])
        return out.astype(bool)

@lru_cache(None)
def orientations(d,P):
    A=adj(seed(d,())[:4]); ans=set()
    for pi in (permutations(range(4)) if d==3 else D4):
        dd=(A[pi[0]]>>pi[2]&1)+2*(A[pi[1]]>>pi[3]&1)
        Q=sum(cat[sum(1<<j for j in range(4) if s>>pi[j]&1)]
              for s in MULTI if P&cat[s])
        ans.add((dd,Q))
    return tuple(sorted(ans))

def masks(p): return tuple(s for s in MULTI if p&cat[s])

with TemporaryDirectory() as td:
    src=Path(td)/'game.c'; so=Path(td)/'game.so'
    src.write_text(csrc)
    subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(src),'-o',str(so)],check=True)
    lib=ct.CDLL(str(so)); lib.run.argtypes=[ct.c_int]*5+[ct.c_void_p]*8; lib.run.restype=None
    start=monotonic(); deadline=start+242
    QS=np.arange(2048,dtype='i4')
    roots={}; B={}; result={}
    for rainbow in (True,False):
        for d in range(4):
            hs=[seed(d,(52,120))] if rainbow else [seed(d,p) for p in NO[d]]
            roots[rainbow,d]=hs
            for H in hs:
                key=rainbow,H
                b=B[key]=Arena(H,req(H),not rainbow)
                P=result[key]=b.test(QS)
                # With only an upper restriction on the alphabet,
                # admitting more exterior types can only help the robber.
                for i in range(11):
                    q=QS[(QS&(1<<i))==0]
                    assert not np.any(P[q]&~P[q|(1<<i)])
    def feasible(r,d,p):
        return all(any(result[r,H][q] for H in roots[r,e]) for e,q in orientations(d,p))
    cases={d:sorted({min(orientations(d,q)) for q in range(2048)}) for d in (0,1,3)}
    def summarize(label):
        for r in (True,False):
            for d in (0,1,3):
                good=[p for e,p in cases[d] if feasible(r,e,p)]
                k=min((p.bit_count() for p in good),default=None)
                print(label,"rainbow" if r else "no-rainbow","diagonal",d,
                      "orbit counts by number of extra masks",sorted(Counter(p.bit_count() for p in good).items()),
                      "fewest",k,"all smallest representatives",[masks(p) for p in good if p.bit_count()==k],
                      "full palette survives",feasible(r,d,ALL),flush=True)
    summarize("marked-root")

    # Now interpret P as the EXACT mask alphabet. Each nonsingleton mask
    # in P must occur at an actual exterior vertex, hence at some full
    # marked neighborhood t projecting to it. Winning required states
    # must survive when that vertex becomes available to the cops.
    # This additional necessary condition need not be monotone in P.
    before={k:v.copy() for k,v in result.items()}
    work=Counter(); finished=set()
    order=sorted(B,key=lambda k:(not k[0],len(k[1]),k[1]))
    for r,H in order:
        if monotonic()>deadline: break
        d=(H[2]&1)+(H[3]&2)
        relevant=[p for p in range(2048) if before[r,H][p] and feasible(r,d,p)]
        base=B[r,H]
        for s in sorted(MULTI,key=lambda s:sum((t&15)==s for t in base.T)):
            outstanding={p for p in relevant if result[r,H][p] and p&cat[s]}
            if not outstanding: continue
            opts=sorted((t for t in base.T if t&15==s),key=lambda t:(-t.bit_count(),t))
            complete=True
            for t in opts:
                if not outstanding: break
                if monotonic()>deadline: complete=False; break
                child=Arena(H+(t,),req(H),not r)
                q=sorted(outstanding)
                passed=child.test(q)
                outstanding.difference_update(p for p,ok in zip(q,passed) if ok)
                work["marked-child arenas"]+=1
                work["child/palette fixed points"]+=len(q)
            if complete:
                for p in outstanding: result[r,H][p]=False
                work["root/palette exclusions by compulsory mask"]+=len(outstanding)
            else: break
        else:
            finished.add((r,H)); continue
        break
    summarize("after compulsory-mask promotion")
    print("finished roots",len(finished),"of",len(B),"work",dict(work),
          "unfinished roots",[(r,H) for r,H in order if (r,H) not in finished])
```

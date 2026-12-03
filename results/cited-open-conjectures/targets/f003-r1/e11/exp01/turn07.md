```python
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co3, with McL:2 the stabilizer of vertex 275. Use the same coordinates as turn 6.
code={0}
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
for i in range(12):
    b=(poly<<i)|(1<<23)
    code.update([w^b for w in code])
hept=sorted(w^(1<<23) for w in code if w.bit_count()==8 and w>>23)
blocks=[w for w in hept if w>>22]+[w for w in hept if not w>>22]
N=276
A=[0]*N
def join(i,j):
    A[i]|=1<<j
    A[j]|=1<<i
for j,w in enumerate(blocks):
    for i in range(22):
        if ((w>>i)&1)^(j<77): join(i,22+j)
for i,j in combinations(range(253),2):
    if (blocks[i]&blocks[j]).bit_count()==(3 if i<77<=j else 1):
        join(22+i,22+j)
def recover(v):
    d={sum(1<<i for i,j in enumerate(v) if A[t]>>j&1):t for t in range(275) if t not in v}
    assert len(d)==253
    return Permutation(v+[d[A[t]&((1<<22)-1)] for t in range(22,275)]+[275])
Jgens=list(map(recover,[
[134,107,116,139,25,58,147,83,53,148,141,204,184,132,242,233,68,7,94,157,216,257],
[52,88,225,138,124,195,145,254,218,13,122,66,51,127,181,126,235,163,94,41,106,131],
[152,39,183,54,79,40,217,88,160,48,89,179,84,47,44,96,247,208,101,108,213,180]]))
Tgens=list(map(recover,[
[160,189,109,50,91,180,40,79,49,185,239,201,6,47,120,265,264,179,102,216,214,183],
[198,65,216,257,153,134,172,243,94,31,247,215,177,170,99,33,147,37,84,176,12,158]]))
coord=list(range(22))+[275]
shift=lambda w:((w<<1)&((1<<23)-1))|(w>>22)
s=list(range(276))
for i in range(23): s[coord[i]]=coord[(i+1)%23]
for i,w in enumerate(blocks): s[22+i]=22+blocks.index(shift(w))
Co=PermutationGroup(Jgens+[Permutation(s)])
J=PermutationGroup(Jgens); T=PermutationGroup(Tgens)
assert [int(g.order()) for g in (Co,J,T)]==[495766656000,1796256000,898128000]
A2=np.array([[A[i]>>j&1 for j in range(N)] for i in range(N)],dtype=np.uint8)
for g in Co.generators:
    u=g.array_form
    delta=A2^A2[np.ix_(u,u)]
    assert np.array_equal(delta,delta[275,None,:]^delta[:,275,None])

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
using U=uint16_t;
using L=int64_t;
const int n=276;
static int d,mode;
static const U *base,*off,*trans,*a,*b;
static const uint8_t *adj;
static int image[n],pre[n],dom[n],used,la[n],lb[n];
static L* tally;
static inline int edge(int x,int y){return adj[x*n+y];}
static bool link(int x,int y){
    if(image[x]>=0) return image[x]==y;
    if(pre[y]>=0 || la[x]!=lb[y]) return false;
    if(used){
        int u=dom[0],v=image[u],delta=edge(x,u)^edge(y,v);
        for(int i=1;i<used;i++){
            int t=dom[i],z=image[t];
            if((edge(t,x)^edge(z,y)^edge(t,u)^edge(z,v))!=delta) return false;
        }
    }
    image[x]=y;pre[y]=x;dom[used++]=x;return true;
}
static void undo(int mark){
    while(used>mark){int x=dom[--used];pre[image[x]]=-1;image[x]=-1;}
}
static bool cycle(int x,int y){
    if(image[x]>=0) return image[x]==y;
    int u=x,v=y;
    do{
        if(!link(u,v) || (mode==2 && !link(v,u))) return false;
        u=a[u]; v=b[v];
    }while(u!=x);
    return v==y;
}
static bool dfs(int k,const U *f){
    if(k==d){
        for(int i=0;i<n;i++) if(f[a[i]]!=b[f[i]]) return false;
        if(mode==2){
            int p=0,q=0;
            for(int i=0;i<n;i++){
                if(f[f[i]]!=i) return false;
                p+=f[i]==i; q+=a[f[i]]==i;
            }
            ++tally[p*(n+1)+q];
        }
        return true;
    }
    bool any=false; U next[n];
    int x=base[k];
    for(int j=off[k];j<off[k+1];j++){
        const U* t=trans+n*j;
        int mark=used,y=f[t[x]];
        if(cycle(x,y)){
            for(int i=0;i<n;i++) next[i]=f[t[i]];
            if(dfs(k+1,next)) any=true;
        }
        undo(mark);
        if(any && mode!=2) break;
    }
    return any;
}
extern "C" L run(int depth,const U* B,const U* O,const U* Tr,const uint8_t* graph,
                  const U* left,const U* right,int op,L* out){
    d=depth;base=B;off=O;trans=Tr;adj=graph;a=left;b=right;mode=op;tally=out;
    used=0;std::fill(image,image+n,-1);std::fill(pre,pre+n,-1);
    U id[n];
    for(int i=0;i<n;i++){
        id[i]=i;int t=a[i];la[i]=1;while(t!=i){++la[i];t=a[t];}
        t=b[i];lb[i]=1;while(t!=i){++lb[i];t=b[t];}
    }
    if(mode!=1) return dfs(0,id);
    // In a point stabilizer, every nonempty transporter fiber has equal size.
    L c=1;
    for(int k=0;k<d;k++){
        int x=base[k],num=0;
        for(int j=off[k];j<off[k+1];j++){
            const U *t=trans+n*j;int mark=used;
            if(t[x]==x || (cycle(x,t[x]) && dfs(k+1,t))) ++num;
            undo(mark);
        }
        c*=num;bool ok=cycle(x,x);assert(ok);
    }
    return c;
}
'''
tmp=TemporaryDirectory()
cpp=Path(tmp.name)/"transport.cpp"
so=Path(tmp.name)/"transport.so"
cpp.write_text(src)
subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(cpp),"-o",str(so)],check=True)
lib=ct.CDLL(str(so)); fn=lib.run
fn.restype=ct.c_int64
fn.argtypes=[ct.c_int]+[ct.c_void_p]*6+[ct.c_int,ct.c_void_p]
I=np.arange(N,dtype=np.uint16)
def pack(x): return np.ascontiguousarray(x,dtype=np.uint16)
def chain(g):
    B=pack(g.base); O=[0]; trs=[]
    for x,D in zip(B,g.basic_transversals):
        for y,t in D.items():
            v=t.array_form
            assert v[x]==y and all(v[p]==p for p in B[:len(O)-1])
            trs.append(v)
        O.append(len(trs))
    assert np.prod(np.diff(O),dtype=object)==g.order()
    return B,pack(O),pack(trs)
chains={id(g):chain(g) for g in (Co,T,J)}
def run(g,a,b,op,out=None):
    B,O,Tr=chains[id(g)]
    return fn(len(B),*[v.ctypes.data for v in (B,O,Tr,A2,a,b)],op,
              out.ctypes.data if out is not None else None)
def powers(a):
    v=[I]; b=a
    while not np.array_equal(b,I): v.append(b); b=a[b]
    return v
def cyclesig(a):
    _,cnt=np.unique([int(np.count_nonzero(v==I)) for v in ()],return_counts=True) if False else (None,None)
    seen=set(); shape=[]
    for i in range(N):
        if i not in seen:
            t=i;m=0
            while t not in seen: seen.add(t);t=int(a[t]);m+=1
            shape.append(m)
    return tuple(sorted(Counter(shape).items()))

def scan(name,sampler,inner=None):
    rng=Random(int(sampler.order()))
    baseorder=int((inner if inner is not None else sampler).order())
    sectors=("T","O") if inner is not None else ("T",)
    groups={"T":inner if inner is not None else sampler,"O":sampler}
    total=Counter(T=1);rec=defaultdict(list)
    def sector(a):
        if inner is None: return "T"
        return "T" if inner.contains(Permutation(a.tolist())) else "O"
    for trial in range(2500):
        a=pack(sampler.coset_unrank(rng.randrange(int(sampler.order()))).array_form)
        sec=sector(a)
        for e,b in enumerate(powers(a)[1:],1):
            t=sec if e%2 else "T"
            if total[t]==baseorder: continue
            g=groups[t]; sig=cyclesig(b)
            if any(run(g,v,b,0) for v,_ in rec[t,sig]): continue
            h=run(g,b,b,1)
            assert h and int(g.order())%h==0
            size=int(g.order())//h
            total[t]+=size;rec[t,sig].append((b,size))
            assert total[t]<=baseorder
            print(name,"found",t,"order",len(powers(b)),"size",size,"coverage",dict(total),flush=True)
        if all(total[t]==baseorder for t in sectors): break
    assert all(total[t]==baseorder for t in sectors)
    rows=sorted(((t,len(powers(a)),size,a.tobytes(),a,sig) for (t,sig),vs in rec.items() for a,size in vs),
                key=lambda v:(v[0]!="T",v[1:4]))
    letters=Counter(); labels={}
    for t,n,size,key,a,sig in rows:
        labels[key]=t+str(n)+chr(65+letters[t,n]);letters[t,n]+=1
    invs=[r for r in rows if r[0]=="T" and r[1]==2]
    allinv=[r for r in rows if r[1]==2]
    fixed={key:int(np.count_nonzero(a==I)) for t,n,size,key,a,sig in allinv}
    # For Co3 fixed-point count distinguishes the involution classes. For McL:2
    # require this across both sectors before using a fixed-count histogram.
    assert len(set(fixed.values()))==len(allinv)
    kval={}
    for _,_,_,hk,h,_ in invs:
        for t in sectors:
            g=groups[t]; out=np.zeros((N+1,N+1),dtype=np.int64)
            assert run(g,h,h,2,out)
            assert out[N,fixed[hk]]==out[fixed[hk],N]==1
            for u,_,_,ak,a,_ in allinv:
                if u==t: kval[ak,hk]=int(out[fixed[ak],fixed[ak]])
    for t,n,size,key,a,sig in rows:
        P=powers(a); g=groups[t]; signs=[cyclesig(v) for v in P]
        w=next(((s,r) for s in range(1,n) for r in range(s+1,n)
                if signs[s]==signs[r] and run(g,P[s],P[r],0)),None)
        cert=None
        if n==2:
            if t=="T" and kval[key,key]: cert=("h=alpha",kval[key,key])
            elif baseorder//size%2==0:
                vals=[(labels[hk],kval[key,hk]) for _,_,_,hk,_,_ in invs]
                if all(v for l,v in vals): cert=("Cauchy-2",vals)
        print(name,labels[key],"size",size,"fusion",w,"k",cert or ("-" if w else "UNRESOLVED"),
              "shape",sig,flush=True)
    print(name,"DONE",len(rows),"classes; covered",dict(total),flush=True)

scan("Co3",Co)
scan("McL",J,T)
tmp.cleanup()
```

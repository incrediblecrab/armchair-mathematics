```python
import ctypes as ct
import itertools as it
import subprocess, tempfile
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

# Canonical side K consists of the eight points with even y.
# Translations of any fiber are still independent and no fiber is rotated.
V=np.arange(65536,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
add=np.array([[(i+j)%4+4*((i//4+j//4)%4) for j in range(16)] for i in range(16)],dtype=np.uint16)
T=np.zeros((16,65536),dtype=np.uint16)
S=np.zeros((65536,17),dtype=np.uint16)
S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
mask=lambda I:sum(1<<int(i) for i in I)
K=0x0f0f
H=[1,mask([0,2]),15,mask([0,2,8,10]),K]
Q=np.array([16//h.bit_count() for h in H])
def project(h):
    return sum(((V&c)!=0).astype(np.int16) for c in set(T[:,h].tolist()))
pr=np.stack([project(h) for h in H])
sub=[h for h in range(1,K+1,2) if h&K==h and h!=K and
     all(int(T[i,h])==h for i in range(16) if h>>i&1)]
kp=[np.min(np.stack([project(h) for h in sub if h.bit_count()==8//q]),axis=0)
    for q in (8,4,2)]
outer=np.zeros((9,9,5),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
align=np.zeros((45,9,5),dtype=np.int32)
# cap[a,j,p] encodes the three lower bounds on projected sizes minus one,
# for the parity-p slice of Sigma_j(A), or -1 if that slice is absent.
cap=np.full((45,9,2),-1,dtype=np.int32)
for k in range(1,9):
    I=V[pc==k]
    for j in range(k+1):
        col=S[I,j]
        outer[k,j]=pr[:,col].min(axis=1)-1
        z[k,j]=np.all(col&1)
    for r in range(k//2+1):
        a=5*k+r
        W=I[pc[I&(~K&65535)]==r]
        for j in range(k+1):
            col=S[W,j]
            align[a,j]=pr[:,col].min(axis=1)-1
            for b,side in enumerate((K,65535^K)):
                x=col&side
                if np.any(x):
                    assert np.all(x)
                    cap[a,j,b]=sum((int(f[x].min())-1)<<(8*t) for t,f in enumerate(kp))

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3
               for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p=1<<i
    P[:,p:2*p]=P[:,:p]|(1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(groups):
    out=[]
    def visit(k,free,stab,seq):
        if k==len(groups):
            out.append(seq)
            return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],groups[k]):
            h=mask(I)
            if h in seen:continue
            orb=P[stab,h]
            seen.update(orb.tolist())
            visit(k+1,free^h,stab[orb==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(out,dtype=np.int16)
def parts(left,top,slots):
    if not left:
        yield ()
    elif slots:
        for x in range(min(left,top),(left+slots-1)//slots-1,-1):
            for r in parts(left-x,x,slots-1):
                yield (x,)+r
@lru_cache(None)
def comp(m):
    return np.array([tuple(y-x-1 for x,y in zip((-1,)+c,c+(12+m-1,)))
                     for c in it.combinations(range(12+m-1),m-1)],dtype=np.int16)

src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <array>
using namespace std;
struct Pat {array<int,9> j{};int odd=0;};
static inline bool full(int x) {
    return ((x+121+(125<<8)+(127<<16))&0x808080)==0x808080;
}
static inline bool insert_eq(int *basis,int v) {
    while(v>1) {
        int i=31-__builtin_clz((unsigned)v);
        if (!basis[i]) {basis[i]=v;return true;}
        v^=basis[i];
    }
    return v==0;
}
extern "C" void run(int m,const int*s,int nj,const unsigned char*js,
                    const int*anchor,const int*A,const int*C,long long*out) {
    vector<Pat> pats(nj);
    for(int k=0;k<nj;k++) for(int i=0;i<m;i++) {
        int j=js[k*m+i];
        pats[k].j[i]=j;
        pats[k].odd|=(j%2)<<(i+1);
    }
    int choices=1;
    for(int i=0;i<m;i++)choices*=1+s[i]/2;
    const int thresholds[]={15,7,3,3,1};
    for(int n=0;n<choices;n++) {
        int v=n,id[9],mix=0;
        for(int i=0;i<m;i++){
            int t=v%(1+s[i]/2);v/=1+s[i]/2;
            id[i]=5*s[i]+t;mix+=(t!=0);
        }
        out[0]++;
        int ac[5]={};
        for(int i=0;i<m;i++)for(int h=0;h<5;h++)
            ac[h]+=A[(id[i]*9+anchor[i])*5+h];
        bool can=false;
        for(int h=0;h<5;h++)can|=(ac[h]<thresholds[h]);
        if(!can)continue;
        out[1]++;
        int base[12]={};
        bool live=true;
        for(auto &P:pats){
            int sum=0,p=0,nd=0,diff[9];
            for(int i=0;i<m;i++){
                const int*c=C+2*(id[i]*9+P.j[i]);
                int b=(c[1]>=0 && (c[0]<0 || c[1]>c[0]));
                sum+=c[b];p^=b;
                if(c[1-b]>=0)diff[nd++]=c[1-b]-c[b];
            }
            int f=full(sum)?(1<<p):0;
            for(int i=0;i<nd && !(f&(1<<(p^1)));i++)
                if(full(sum+diff[i]))f|=1<<(p^1);
            // The one-toggle test is sufficient, not necessary. If it
            // leaves a parity untested, check every remaining combination.
            if(nd>=2 && f!=3){
                int sums[512]={sum};
                for(int i=0;i<nd && f!=3;i++){
                    int l=1<<i;
                    for(int j=0;j<l;j++){
                        int x=sums[j]+diff[i];
                        sums[l+j]=x;
                        if(full(x))f|=1<<(p^1^__builtin_parity((unsigned)j));
                    }
                }
            }
            if(f==3 || (f && !insert_eq(base,P.odd+(f==1)))) {
                live=false;break;
            }
        }
        if(live){out[2]++;out[3+mix]++;}
    }
}
'''
D=tempfile.TemporaryDirectory()
root=Path(D.name)
(root/"calc.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(root/"calc.cpp"),"-o",str(root/"calc.so")],check=True)
lib=ct.CDLL(str(root/"calc.so"))
ptr=ct.c_void_p
lib.run.argtypes=[ct.c_int,ptr,ct.c_int,ptr,ptr,ptr,ptr,ptr]
lib.run.restype=None

counts=Counter()
mixhist=Counter()
examples=[]
for s in parts(25,8,9):
    m=len(s)
    rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
    L=np.array(s,dtype=np.int32)
    J=comp(m)
    J=J[np.all(J<=L,axis=1)]
    C=sum(outer[k,J[:,i]] for i,k in enumerate(s))
    possible=C<Q-1
    mx=np.max(np.where(possible,Q,0),axis=1)
    fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
    valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
    # Index-2-only anchors have already been exhausted in run 4.
    keep=~valid[:,(mx<=2)|fixed].any(axis=1)
    rows,valid=rows[keep],valid[keep]
    if not len(rows):continue
    active=(J>0)&(J<L)
    score=np.sum(active*(1+L),axis=1)
    order=np.lexsort((-C[:,0],-score,mx))
    check=np.lexsort((-score,-C[:,0],mx))
    for row,v in zip(rows,valid):
        h=order[np.argmax(v[order])]
        a=np.ascontiguousarray(J[h],dtype=np.int32)
        js=np.ascontiguousarray(J[check[v[check]]],dtype=np.uint8)
        out=np.zeros(13,dtype=np.int64)
        lib.run(m,L.ctypes.data,len(js),js.ctypes.data,a.ctypes.data,
                align.ctypes.data,cap.ctypes.data,out.ctypes.data)
        counts[m,"profiles"]+=1
        counts[m,"splits"]+=int(out[0])
        counts[m,"aligned"]+=int(out[1])
        counts[m,"consistent"]+=int(out[2])
        counts[m,"left"]+=bool(out[2])
        for i,k in enumerate(out[3:]):
            mixhist[i]+=int(k)
        if out[2] and len(examples)<8:examples.append((s,row.tolist(),a.tolist(),int(out[2])))
assert sum(counts[m,"profiles"] for m in range(4,10))==12370
print("support: previously unanchored profiles, minority-count tuples, anchor-compatible tuples, consistent tuples, profiles still live")
for m in range(4,10):
    print(m,[counts[m,x] for x in ("profiles","splits","aligned","consistent","left")])
print("consistent tuples by #mixed fibers:",sorted(mixhist.items()))
print("first incomplete profiles (not counterexamples):",examples)
D.cleanup()
```

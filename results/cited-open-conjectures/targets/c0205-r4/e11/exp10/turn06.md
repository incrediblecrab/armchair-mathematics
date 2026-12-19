```python
from itertools import combinations, permutations
from collections import Counter
import os, shutil, subprocess, tempfile, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
H = [e for e in E if e[0]>=7 and e[1]<7]
L = [e for e in E if e[0]<7 and e[1]>=7]
groups = [g for g in combinations(L,2) if len({a for a,b in g})==len({b for a,b in g})==2]
assert (len(E),len(H),len(L),len(groups))==(63,13,6,11)

# Exact one-witness projection for unrestricted signs. Sort the two labels
# of EACH fiber in the order X < separator < Y. For an ordinary singleton
# matching a noncrossing signing exists iff |X_tail|+|Y_head|<=2; the
# straight matching realizes that condition in sorted order. Doubled arcs
# are K_2,2 and a simple loop is forced to be crossed between the sheets.
# Give the tested singleton the crossed sign and delete t0->h1. Its mate
# t1->h0 cannot cross unless both fibers are wholly on their respective
# shores, which was impossible before sorting. Thus a cut for ANY signing
# implies a cut in this one canonical graph. Conversely the canonical
# graph is itself an allowed signing (possibly different for each test).

src = r'''
#include <stdint.h>
#include <string.h>
typedef unsigned long long U;
#define B(x) (1ULL<<(x))
static int flow4(const U *in,int s,int t){
    U a[60]; memcpy(a,in,sizeof a);
    for(int k=0;k<4;k++){
        U seen=B(s); int pred[60],q[60],b=0,n=1; q[0]=s;
        while(b<n && !(seen&B(t))){
            int u=q[b++]; U m=a[u]&~seen; seen|=m;
            while(m){ int v=__builtin_ctzll(m); m&=m-1;
                pred[v]=u; q[n++]=v; }
        }
        if(!(seen&B(t))) return k;
        for(int v=t;v!=s;){int u=pred[v]; a[u]&=~B(v); a[v]|=B(u); v=u;}
    }
    return 4;
}
void batch(int n,const unsigned char *mats,const unsigned char *tails,
           const unsigned char *heads,unsigned short *bad,unsigned char *mix){
    for(int i=0;i<n;i++){
        const unsigned char *m=mats+196*i;
        U a[60]={0}; int valid=1, mixers=0;
        for(int u=0;u<28;u++) a[u]=B(u+32);
        for(int t=0;t<14;t++) for(int h=0;h<14;h++){
            int z=m[14*t+h]; if(!z) continue;
            if(z>2 || (t==h && z>1))valid=0;
            if(t!=h){a[32+t]|=B(h);a[46+t]|=B(h+14);}
            if(z==2 || t==h){
                mixers++;a[32+t]|=B(h+14);a[46+t]|=B(h);
            }
        }
        mix[i]=mixers;
        if(!valid){bad[i]=65535;continue;}
        unsigned mask=0;
        for(int j=0;j<13;j++){
            int t=tails[j],h=heads[j]; if(!m[14*t+h])continue;
            a[32+t]&=~B(h);a[46+t]&=~B(h+14);a[46+t]|=B(h);
            if(flow4(a,32+t,h+14)==4)mask|=1U<<j;
            a[46+t]&=~B(h);a[32+t]|=B(h);a[46+t]|=B(h+14);
        }
        bad[i]=mask;
    }
}
'''
def scipy_test(m):
    if m.max()>2 or m.diagonal().max()>1: return 65535
    net = np.zeros((56,56),np.int32)
    for i in range(28): net[i,i+28]=1
    for u,v in zip(*m.nonzero()):
        if u!=v: net[28+u,v]=net[42+u,14+v]=1
        if u==v or m[u,v]==2: net[28+u,14+v]=net[42+u,v]=1
    mask=0
    for j,(u,v) in enumerate(H):
        if not m[u,v]: continue
        net[28+u,v]=net[42+u,14+v]=0
        net[42+u,v]=1
        if maximum_flow(csr_matrix(net),28+u,14+v).flow_value>=4: mask |= 1<<j
        net[42+u,v]=0
        net[28+u,v]=net[42+u,14+v]=1
    return mask

def run():
    import ctypes
    start=time.monotonic()
    P=np.array(list(permutations(range(13),4)),dtype=np.int16)
    M=np.zeros((14,14),np.uint8)
    for e in E:M[e]=1
    T,A=(np.ascontiguousarray(v,dtype=np.uint8) for v in zip(*H))
    hist=Counter(); survmix=Counter(); example=[]; validtotal=0
    with tempfile.TemporaryDirectory() as d:
        cc=shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        native=None
        if cc:
            p=os.path.join(d,"f.c"); lib=os.path.join(d,"f.so")
            with open(p,"w") as f:f.write(src)
            subprocess.run([cc,"-O3","-shared","-fPIC",p,"-o",lib],check=True)
            native=ctypes.CDLL(lib).batch
            native.argtypes=[ctypes.c_int]+[ctypes.c_void_p]*5
            native.restype=None
        print("native batch:",bool(native),"H lex order",H,flush=True)
        for g in groups:
            removed=[b for b in L if b not in g]
            n=len(P) if native else 200
            mats=np.broadcast_to(M,(n,14,14)).copy()
            i=np.arange(n)
            for j,(u,v) in enumerate(removed):
                t,h=T[P[:n,j]],A[P[:n,j]]
                mats[i,u,v]-=1
                mats[i,t,h]-=1
                mats[i,u,h]+=1
                mats[i,t,v]+=1
            bad=np.zeros(n,np.uint16)
            mix=np.zeros(n,np.uint8)
            if native:
                native(n,*(x.ctypes.data for x in (mats,T,A,bad,mix)))
                for k in (0,11,205,17019):
                    assert int(bad[k])==scipy_test(mats[k])
            else:
                for k,m in enumerate(mats):
                    bad[k]=scipy_test(m)
                    mix[k]=np.sum(np.diag(m)>0)+np.sum((m>=2)&~np.eye(14,dtype=bool))
            counts=Counter(int(x).bit_count() for x in bad if x!=65535)
            hist.update(counts)
            validtotal+=sum(counts.values())
            survmix.update(map(int,mix[bad==0]))
            ix=np.flatnonzero(bad==0)
            if len(ix):
                example.append((g,[(H[j],b) for j,b in zip(P[ix[0]],removed)]))
            print("retained",g,"examined",n,"nonsimple-for-all-signs",int(sum(1 for x in bad if x==65535)),
                  "passing all single-witness tests",len(ix),"histogram",sorted(counts.items()),
                  "s",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>215:break
    print("total sign-admissible pairings",validtotal,
          "histogram (#individually impossible base heavy edges, pairings)",sorted(hist.items()),
          "all-nine-pass counts by number of forced mixers",sorted(survmix.items()),
          "first passing repair per retained pair",example,flush=True)
run()
```

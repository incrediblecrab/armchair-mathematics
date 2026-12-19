```python
import ctypes as ct
import shutil
import subprocess
import tempfile
from pathlib import Path
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Given a permitted universe V, compute bounds for ALL its invariant
# VC<=7 antichains, without enumerating the choices of members in V.
# Each row uses a 9+7 split, the replayed nine-point antichain inequality,
# and monotone downshifts of the outside pattern. Score each 7-face
# orbit separately. The LP only proposes mixtures: certify with integers.
source = r'''
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 B;
typedef struct { B pat[512], low[5], top[5], half[7];
                 int pop[512], ord[7]; } Ctx;
static int pc(B x) {
    return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));
}
static void project(Ctx *c, B *a, int q, int p) {
    int len=1<<c->pop[q];
    if(c->pop[q]<=4) {
        B v=a[0]; for(int i=1;i<len && v;i++) v &= a[i];
        c->pat[q]=v;
    }
    for(int i=p;i<9;i++) {
        int g=1<<c->pop[q&((1<<i)-1)], bit=1<<i;
        B z[256]; int j=0;
        for(int r=0;r<len;r+=2*g)
            for(int t=0;t<g;t++) z[j++]=a[r+t]|a[r+t+g];
        project(c,z,q^bit,i+1);
    }
}
void rows(const uint16_t *idx, const int16_t *sev, const uint8_t *ok,
          int nb, int ns, const int *orders, int no, int *out) {
    Ctx c; memset(&c,0,sizeof(c));
    int price[]={252,224,189,144,84};
    for(int x=0;x<512;x++) c.pop[x]=__builtin_popcount(x);
    for(int t=0;t<128;t++) {
        B b=(B)1<<t;
        for(int i=0;i<7;i++) if(!(t>>i&1)) c.half[i]|=b;
        for(int s=0;s<5;s++) {
            if(c.pop[t]+s<=6) c.low[s]|=b;
            if(c.pop[t]+s==7) c.top[s]|=b;
        }
    }
    for(int j=0;j<nb;j++,idx+=65536,sev+=65536) {
        B a[512];
        for(int x=0;x<512;x++) {
            uint64_t v[2]={0,0};
            for(int t=0;t<128;t++) v[t>>6]|=(uint64_t)ok[idx[128*x+t]]<<(t&63);
            a[x]=(B)v[0]|((B)v[1]<<64);
        }
        project(&c,a,511,0);
        for(int h=0;h<no;h++,out+=ns+1) {
            for(int x=0;x<512;x++) if(c.pop[x]<=4) {
                B v=c.pat[x];
                for(int u=0;u<7;u++) {
                    int i=orders[7*h+u],d=1<<i;
                    v=((v|(v>>d))&c.half[i])|((v&(v<<d))&~c.half[i]);
                }
                int s=c.pop[x],p=price[s];
                out[0]+=p*pc(v&c.low[s]);
                v &= c.top[s];
                for(int half=0;half<2;half++) {
                    uint64_t z=(uint64_t)(v>>(64*half));
                    while(z) {
                        int t=64*half+__builtin_ctzll(z);
                        out[1+sev[x*128+t]]+=p; z &= z-1;
                    }
                }
            }
        }
    }
}
'''
def run(lib):
    pw=[1]
    for _ in range(15):
        u=2*pw[-1]; pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    p=np.array([[b if x==0 else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
                for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):
            v[t]=v[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):
        return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32); reps=[]; w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[:240])
            oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w); w=np.array(w); rank=np.array([s.bit_count() for s in reps])
    seven=np.flatnonzero(rank==7); ns=len(seven); ws=w[seven]
    ren=np.full(n,-1,dtype=np.int16); ren[seven]=np.arange(ns)
    def subs(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    idx=np.array([oid[subs(s)[:,None]|subs(65535^s)] for s in reps
                  if s.bit_count()==9],dtype=np.uint16)
    sev=ren[idx].copy()
    orders=np.array([np.arange(7),np.arange(6,-1,-1)],dtype=np.int32)
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    lib.rows.argtypes=[ct.c_void_p]*3+[ct.c_int]*2+[ct.c_void_p,ct.c_int,ct.c_void_p]
    lib.rows.restype=None
    def cert(ok,can):
        out=np.zeros((len(idx)*len(orders),ns+1),dtype=np.int32)
        lib.rows(ptr(idx),ptr(sev),ptr(ok),len(idx),ns,ptr(orders),len(orders),ptr(out))
        low=out[:,0].astype(np.int64)
        A=out[:,1:][:,can].astype(np.int64)
        weights=ws[can]; nr=len(low); g=len(weights)
        def bound(z):
            D=252*int(z.sum())
            v=10*int(z@low)-80080*D+int(np.maximum(0,10*(z@A)-3*D*weights).sum())
            return v//D
        z=np.repeat(w[rank==9],len(orders))
        u=bound(z)
        if u<=0:return u
        # Work in units of members rather than Delta to condition the LP.
        sol=linprog(np.r_[low/252,np.ones(g)],
                    A_ub=np.hstack((A.T/252,-np.eye(g))) if g else None,
                    b_ub=.3*weights if g else None,
                    A_eq=np.r_[np.ones(nr),np.zeros(g)][None,:],b_eq=[1],
                    bounds=(0,None),method='highs')
        assert sol.success
        z=np.rint(sol.x[:nr]*1000000).astype(np.int64)
        return min(u,bound(z))
    bits=[1<<i for i in range(n)]
    def mask(it):return sum(bits[int(i)] for i in it)
    ALL=(1<<n)-1
    comp=[]
    for s in reps:
        comp.append(mask(set(oid[subs(s)])|set(oid[s|subs(65535^s)])))
    def boolvec(M):
        return np.unpackbits(np.frombuffer(M.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n].copy()
    F=[]
    for i in seven:
        s=reps[i];a,b=subs(s),subs(65535^s)
        hits=np.zeros((128,n),dtype=np.uint8)
        hits[np.arange(128)[:,None],oid[a[:,None]|b]]=1
        F.append([int.from_bytes(v.tobytes(),'little') for v in
                  np.packbits(hits,axis=1,bitorder='little')])
    def test(V):
        return cert(boolvec(V),np.array([all(P&V for P in Q) for Q in F]))
    print('unrestricted sanity upper',test(ALL),flush=True)
    # Quotient endpoint pairs by Frobenius. Exact maximum width is
    # tested by the integer matching flow before the fiber certificate.
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import maximum_flow
    rr=[];cc=[];dd=[]
    def edge(i,j,v):
        rr.append(i);cc.append(j);dd.append(v)
    for i,s in enumerate(reps):
        edge(2*n,i,w[i]);edge(n+i,2*n+1,w[i]);edge(n+i,i,65537)
        for j in set(oid[[s|(1<<k) for k in range(16) if not s>>k&1]]):
            edge(i,n+int(j),65537)
    graph=csr_matrix((np.array(dd,dtype=np.int32),(rr,cc)),shape=(2*n+2,2*n+2))
    def loc(i,j):
        a=graph.indptr[i]
        return a+np.searchsorted(graph.indices[a:graph.indptr[i+1]],j)
    src=[loc(2*n,i) for i in range(n)];dst=[loc(n+i,2*n+1) for i in range(n)]
    def width(V):
        a=boolvec(V)*w
        graph.data[src]=a;graph.data[dst]=a
        return int(a.sum()-maximum_flow(graph,2*n,2*n+1).flow_value)
    assert width(ALL)==12870
    fr=np.array([oid[img(s)[::240]] for s in reps])
    rng=np.random.default_rng(16); start=monotonic()
    for lo,hi in [(5,7),(5,8),(6,9),(6,8),(7,9),(6,7),(7,8)]:
        R=mask(np.flatnonzero((lo<=rank)&(rank<=hi)))
        cases=[]
        for i in np.flatnonzero(rank==lo).tolist():
            for j in np.flatnonzero(rank==hi).tolist():
                if comp[i]&bits[j] or (i,j)!=min(zip(fr[i],fr[j])):continue
                V=(R&~(comp[i]|comp[j]))|bits[i]|bits[j]
                u=width(V)
                if u>8008:cases.append((i,j,V,u))
        rng.shuffle(cases); hist=Counter(); worst=None; done=0
        # Sample each large stratum before spending the budget on one.
        for i,j,V,u in cases[:100]:
            if monotonic()-start>247:break
            ub=min(test(V),10*(u-8008))
            hist['nonpositive' if ub<=0 else 'positive upper']+=1
            if worst is None or ub>worst[0]:worst=(ub,hex(reps[i]),hex(reps[j]),u)
            done+=1
        print('endpoints',lo,hi,'width-surviving inequivalent pairs',len(cases),
              'tested',done,dict(hist),'worst (upper,pins,width)',worst,flush=True)
        if monotonic()-start>247:break
    print('elapsed',round(monotonic()-start,2))
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'fiber.c'; so=Path(d)/'fiber.so'
    c.write_text(source)
    subprocess.run([shutil.which('cc') or 'gcc','-O3','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```

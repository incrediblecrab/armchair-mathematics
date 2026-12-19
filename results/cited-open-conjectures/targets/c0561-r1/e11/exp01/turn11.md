```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from time import monotonic
import numpy as np

# Every two-rank antichain is in a maximal compatible rectangle:
# X is a set of first-rank orbits and Y consists of ALL second-rank
# orbits incomparable to X; conversely X is the full common neighborhood
# of Y. Enumerate CLOSED rectangles, never subfamilies of a pure layer.
# Size >8008 implies that at least one side weighs >=4005.
src=r'''
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t U;
typedef struct {int n,m,rev; U all,other,adj[64],bad[64]; int w[64],v[64];
 int wx[4][65536],wy[4][65536]; uint64_t nodes,hist[65],nr;
 U *out; int cap,overflow; } C;
static int mass(U x,int a[4][65536]){
 return a[0][x&65535]+a[1][(x>>16)&65535]+a[2][(x>>32)&65535]+a[3][x>>48];
}
static void walk(C*c,U X,U Y,int start,int mx,int my){
 c->nodes++;
 if(mx+my>8008 && (!c->rev || my<4005)){
  if(c->nr<c->cap){c->out[2*c->nr]=X;c->out[2*c->nr+1]=Y;}
  else c->overflow=1;
  c->nr++;int h=__builtin_popcountll(Y);c->hist[h]++;
 }
 U cand=(c->other&~Y)&(~(U)0<<start);
 while(cand){
  U b=cand&-cand;cand^=b;int j=__builtin_ctzll(b);
  U Z=X&~c->bad[j];int mz=mass(Z,c->wx);
  if(mz<4005)continue;
  U closed=Y|b,rest=c->other&~closed; int canonical=1;
  while(rest){U d=rest&-rest;rest^=d;int k=__builtin_ctzll(d);
   if(!(Z&c->bad[k])){if(k<j){canonical=0;break;}closed|=d;}}
  if(!canonical)continue;
  int mw=mass(closed,c->wy);
  if(mz+mass(closed|cand,c->wy)<=8008)continue;
  walk(c,Z,closed,j+1,mz,mw);
 }
}
void census(int n,int m,U*bad,int*w,int*v,int rev,U*out,int cap,U*stats){
 C*c=calloc(1,sizeof(C));c->n=n;c->m=m;c->rev=rev;c->cap=cap;c->out=out;
 c->all=((U)1<<n)-1;c->other=((U)1<<m)-1;
 for(int i=0;i<n;i++)c->w[i]=w[i];
 for(int i=0;i<m;i++){c->v[i]=v[i];c->bad[i]=bad[i];}
 for(int b=0;b<4;b++)for(int x=1;x<65536;x++){
  int j=16*b+__builtin_ctz(x);
  c->wx[b][x]=c->wx[b][x&(x-1)]+(j<n?c->w[j]:0);
  c->wy[b][x]=c->wy[b][x&(x-1)]+(j<m?c->v[j]:0);}
 U init=0;for(int j=0;j<m;j++)if(!bad[j])init|=(U)1<<j;
 walk(c,c->all,init,0,mass(c->all,c->wx),mass(init,c->wy));
 stats[0]=c->nodes;stats[1]=c->nr;stats[2]=c->overflow;
 for(int k=0;k<65;k++)stats[k+3]=c->hist[k];free(c);
}
'''
def run(lib):
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    pm=np.array([[b if x==0 else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
                 for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[:240])
            oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);rk=np.array([s.bit_count() for s in reps]);w=np.array(w,dtype=np.int32)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def bits(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x-=b
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    lib.census.argtypes=[ct.c_int,ct.c_int]+[ct.c_void_p]*3+[ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p]
    lib.census.restype=None
    pop=np.array([i.bit_count() for i in range(65536)])
    seven=np.flatnonzero(rk==7);eight=np.flatnonzero(rk==8)
    # A deterministic list of shift orders. Each one is averaged over
    # the affine group for free. Also use the complementary envelope,
    # whose subfamilies shatter precisely the same labeled faces.
    rng=np.random.default_rng(20261202)
    orders=[rng.permutation(16).tolist() for _ in range(32)]
    F=[]
    for i in np.r_[seven,eight]:
        s=reps[i];a,b=sub(s),sub(65535^s)
        hits=np.zeros((len(a),n),dtype=np.uint8)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=1
        F.append((int(i),[int.from_bytes(row.tobytes(),'little') for row in
                          np.packbits(hits,axis=1,bitorder='little')]))
    def test(ids):
        mask=sum(1<<int(i) for i in ids)
        can=np.array([all(p&mask for p in Q) for i,Q in F[:len(seven)]])
        h7=int(w[seven][can].sum())
        h8=sum(int(w[i]) for i,Q in F[len(seven):] if all(p&mask for p in Q))
        E=np.isin(oid,ids);size=int(E.sum())
        assert size>8008
        if not h8 and 10*(size-8008)>3*h7:
            print('POSITIVE ENVELOPE',size,h7,h8,[hex(reps[i]) for i in ids],flush=True)
            raise ArithmeticError
        best=10*(size-8008);last=0
        for direction in (False,True):
            base=E[::-1].copy() if direction else E
            c=np.zeros(len(seven),dtype=np.int64);l=0
            for r,ordr in enumerate(orders,1):
                a=base.copy()
                for b in ordr:
                    v=a.reshape(-1,2,1<<b);lo=v[:,0].copy()
                    v[:,0]|=v[:,1];v[:,1]&=lo
                l+=int(a[pop<=6].sum())
                c+=np.bincount(oid[a&(pop==7)],minlength=n)[seven]
                ub=(10*l-80080*r+int(np.maximum(0,(10*c-3*r*w[seven])[can]).sum()))//r
                best=min(ub,best);last=r
                if best<=0:return best,h7,h8,last
        return best,h7,h8,last
    rng2=np.random.default_rng(117);start=monotonic()
    for lo,hi in [(5,8),(6,9),(7,9),(6,8),(7,8)]:
        I=np.flatnonzero(rk==lo).tolist();J=np.flatnonzero(rk==hi).tolist()
        M=np.zeros((len(I),len(J)),dtype=bool)
        for b,j in enumerate(J):
            z=set(oid[sub(reps[j])])
            M[:,b]=[i in z for i in I]
        total=0;samples=[];census=[]
        for rev in (0,1):
            L,R=(I,J) if not rev else (J,I)
            mat=M if not rev else M.T
            assert len(L)<64 and len(R)<64
            bad=np.array([sum(1<<int(i) for i in np.flatnonzero(mat[:,j]))
                          for j in range(len(R))],dtype=np.uint64)
            cap=1000000
            out=np.empty((cap,2),dtype=np.uint64);stat=np.zeros(68,dtype=np.uint64)
            wl=w[L].copy();wr=w[R].copy()
            lib.census(len(L),len(R),ptr(bad),ptr(wl),ptr(wr),rev,ptr(out),cap,ptr(stat))
            nn=int(stat[1]);total+=nn
            census.append((int(stat[0]),nn,[(i,int(x)) for i,x in enumerate(stat[3:]) if x]))
            # Check every envelope in small strata, a reproducible sample
            # otherwise. Never claim exhaustion when only sampled.
            avail=min(cap,nn)
            for t in rng2.choice(avail,size=min(avail,180),replace=False):
                x,y=map(int,out[t])
                if not x or not y:continue  # pure layers already certified
                assert not any(int(bad[j])&x for j in bits(y))
                ids=[L[i] for i in bits(x)]+[R[j] for j in bits(y)]
                samples.append(ids)
        print('ranks',lo,hi,'maximal rectangles size>8008',total,
              'per orientation (nodes,number,hist by other-orbit count)',census,flush=True)
        solved=0;hist=Counter();worst=None
        for ids in samples:
            if monotonic()-start>244:break
            ub,h7,h8,r=test(ids);solved+=1
            hist['certified nonpositive' if ub<=0 else 'unresolved']+=1
            if worst is None or ub>worst[0]:
                worst=(ub,int(w[ids].sum()),h7,h8,len(ids))
        print('mixed rectangles tested',solved,dict(hist),'worst (upper,size,h7,h8,#orbits)',
              worst,'elapsed',round(monotonic()-start,2),flush=True)
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'rect.c';so=Path(d)/'rect.so';c.write_text(src)
    subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```

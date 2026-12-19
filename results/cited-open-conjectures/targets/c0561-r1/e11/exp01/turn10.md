```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from functools import lru_cache
from time import monotonic
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

# Apply the nine-point certificate to the actual paired-chain witness
# universes, not just endpoint pins. If it is inconclusive, partition
# on an additional member orbit and re-certify both children.
C = r'''
#include <stdint.h>
typedef unsigned __int128 B;
static void proj(B *a,int q,int p,B *pat){
 int n=1<<__builtin_popcount(q);
 if(__builtin_popcount(q)<=4){B v=a[0];for(int i=1;i<n&&v;i++)v&=a[i];pat[q]=v;}
 for(int j=p;j<9;j++){B z[256];int g=1<<__builtin_popcount(q&((1<<j)-1)),k=0;
  for(int i=0;i<n;i+=2*g)for(int t=0;t<g;t++)z[k++]=a[i+t]|a[i+g+t];
  proj(z,q^(1<<j),j+1,pat);}
}
static int pc(B a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll((uint64_t)(a>>64));}
void rows(uint16_t *idx,int16_t *sv,uint8_t *ok,int nb,int ns,int *out){
 int pr[]={252,224,189,144,84}; B half[7]={0},low[5]={0},top[5]={0};
 for(int t=0;t<128;t++){B b=(B)1<<t;int k=__builtin_popcount(t);
  for(int j=0;j<7;j++)if(!(t>>j&1))half[j]|=b;
  for(int j=0;j<5;j++){if(j+k<=6)low[j]|=b;if(j+k==7)top[j]|=b;}}
 for(int j=0;j<nb;j++,idx+=65536,sv+=65536){B a[512],pat[512];
  for(int x=0;x<512;x++){uint64_t u=0,v=0;
   for(int t=0;t<64;t++){u|=(uint64_t)ok[idx[128*x+t]]<<t;v|=(uint64_t)ok[idx[128*x+t+64]]<<t;}
   a[x]=(B)u|((B)v<<64);}
  proj(a,511,0,pat);
  for(int h=0;h<2;h++,out+=ns+1)for(int x=0;x<512;x++){
   int s=__builtin_popcount(x);if(s>4)continue; B y=pat[x];
   for(int k=0;k<7;k++){int i=h?6-k:k,d=1<<i;y=((y|(y>>d))&half[i])|((y&(y<<d))&~half[i]);}
   out[0]+=pr[s]*pc(y&low[s]);y&=top[s];
   for(int b=0;b<2;b++){uint64_t v=(uint64_t)(y>>(64*b));
    while(v){out[1+sv[128*x+64*b+__builtin_ctzll(v)]]+=pr[s];v&=v-1;}}}}
}
'''
def run(lib):
    start=monotonic()
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    p=np.array([[b if not x else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
                for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):v[t]=v[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[:240]);oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);rk=[s.bit_count() for s in reps];w=np.array(w,dtype=np.int32)
    bb=[1<<i for i in range(n)]
    def bits(a):
        while a:
            b=a&-a;yield b.bit_length()-1;a-=b
    def mask(it):return sum(bb[int(i)] for i in it)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def vec(x):
        return np.unpackbits(np.frombuffer(x.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n].copy()
    rank=[mask(i for i in range(n) if rk[i]==k) for k in range(17)]
    seven=list(bits(rank[7]));ns=len(seven);ws=w[seven].astype(np.int64)
    comp=[];rr=[];cc=[];dd=[]
    def edge(i,j,v):
        rr.append(i);cc.append(j);dd.append(v)
    for i,s in enumerate(reps):
        comp.append(mask(set(oid[sub(s)])|set(oid[s|sub(65535^s)])))
        edge(2*n,i,w[i]);edge(n+i,2*n+1,w[i]);edge(n+i,i,65537)
        for j in set(oid[[s|(1<<k) for k in range(16) if not s>>k&1]]):
            edge(i,n+int(j),65537)
    gr=csr_matrix((np.array(dd,dtype=np.int32),(rr,cc)),shape=(2*n+2,2*n+2))
    def loc(i,j):
        a=gr.indptr[i];return a+np.searchsorted(gr.indices[a:gr.indptr[i+1]],j)
    src=[loc(2*n,i) for i in range(n)];dst=[loc(n+i,2*n+1) for i in range(n)]
    @lru_cache(maxsize=100000)
    def width(V):
        a=vec(V)*w;gr.data[src]=a;gr.data[dst]=a
        return int(a.sum()-maximum_flow(gr,2*n,2*n+1).flow_value)
    assert width((1<<n)-1)==12870
    faces={}
    for i in bits(rank[7]|rank[8]):
        s=reps[i];a,b=sub(s),sub(65535^s)
        hits=np.zeros((len(a),n),dtype=np.uint8)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=1
        faces[i]=[int.from_bytes(v.tobytes(),'little') for v in
                  np.packbits(hits,axis=1,bitorder='little')]
    idx=np.array([oid[sub(reps[j])[:,None]|sub(65535^reps[j])] for j in bits(rank[9])],
                 dtype=np.uint16)
    ren=np.full(n,-1,dtype=np.int16);ren[seven]=np.arange(ns)
    sev=ren[idx].copy(); nr=2*len(idx)
    lib.rows.argtypes=[ct.c_void_p]*3+[ct.c_int]*2+[ct.c_void_p]
    lib.rows.restype=None
    def ptr(x):return ct.c_void_p(x.ctypes.data)
    uniform=np.repeat(w[list(bits(rank[9]))],2).astype(np.int64)
    active=Counter()
    def cert(V,pins):
        # Shattering pins fixes a face to 1; failure even in the universe
        # fixes it to 0. Only the remaining indicators need LP slack.
        forced=np.array([all(pins&t for t in faces[i]) for i in seven])
        can=np.array([all(V&t for t in faces[i]) for i in seven])
        for i in bits(rank[8]):
            if all(pins&t for t in faces[i]):return -1
        a=vec(V);out=np.zeros((nr,ns+1),dtype=np.int32)
        lib.rows(ptr(idx),ptr(sev),ptr(a),len(idx),ns,ptr(out))
        low=out[:,0].astype(np.int64)+out[:,1:][:,forced].sum(axis=1)
        const=80080+3*int(ws[forced].sum())
        free=can&~forced;A=out[:,1:][:,free].astype(np.int64);wt=ws[free]
        def bound(z):
            D=252*int(z.sum())
            return (10*int(z@low)-const*D+
                    int(np.maximum(0,10*(z@A)-3*D*wt).sum()))//D
        u=bound(uniform)
        if u<=0:return u
        # A single row sometimes suffices.
        us=10*low-const*252+np.maximum(0,10*A-756*wt).sum(axis=1)
        if int(us.min())<=0:return int(us.min())//252
        g=len(wt)
        sol=linprog(np.r_[low/252,np.ones(g)],
                    A_ub=np.hstack((A.T/252,-np.eye(g))) if g else None,
                    b_ub=.3*wt if g else None,
                    A_eq=np.r_[np.ones(nr),np.zeros(g)][None,:],b_eq=[1],
                    bounds=(0,None),method='highs')
        assert sol.success
        z=np.rint(sol.x[:nr]*1000000).astype(np.int64)
        return min(u,bound(z))
    # Seed census; a seed is necessary by the opposite-chain averaging
    # argument, and its pins are actual full- and empty-trace witnesses.
    # Retain exact ordered pairs for which the opposite chains can exist.
    def seeds(lo,hi):
        R=sum(rank[lo:hi+1]);D={}
        for i,Q in faces.items():
            s=reps[i];k=rk[i]
            if img(s).min()!=s:continue
            stab=np.flatnonzero(img(s)==s);ext=sub(65535^s).tolist();pairs=set()
            for u in ext:
                a=(s|u).bit_count()
                if not lo<=a<=hi:continue
                for B in ext:
                    b=B.bit_count()
                    if not lo<=b<=hi or comb(16,a)+comb(16,b)<=16016:continue
                    if k==7 and not ((a==7 and b in (6,7)) or (b==9 and a in (9,10))):continue
                    if k==8 and not b<=8<=a:continue
                    if (u&B).bit_count()!=max(0,a+b-16):continue
                    l=int(oid[s|u]);r=int(oid[B])
                    if l!=r and comp[l]&bb[r]:continue
                    pairs.add((l,r))
            for t,cut in zip(sub(s).tolist()[1:-1],Q[1:-1]):
                if img(t)[stab].min()!=t:continue
                U=R&~cut
                if width(U)<=8008:continue
                for l,r in pairs:
                    P=bb[l]|bb[r]
                    if P&cut:continue
                    V=(U&~(comp[l]|comp[r]))|P
                    if width(V)>8008:D[V,P]=(s,t)
        return D
    def prove(V,P,depth,stats):
        stats['nodes']+=1
        if width(V)<=8008 or any(V&~R==0 for R in rank):
            stats['width/pure']+=1;return True
        u=cert(V,P)
        if u<=0:stats['fiber']+=1;return True
        if depth==0:return False
        # Once the family is inside an antichain, continue branching
        # rather than treating its own shattering as that of all subsets.
        choices=V&~P
        if not choices:
            F=np.flatnonzero(vec(V)[oid])
            h=[sum(int(w[i]) for i in bits(rank[k]) if len(np.unique(F&reps[i]))==1<<k)
               for k in (7,8)]
            assert all(not(comp[i]&V&~bb[i]) for i in bits(V))
            if h[1]==0 and 10*(len(F)-8008)>3*h[0]:
                print('POSITIVE',len(F),h,'orbit reps',[hex(reps[i]) for i in bits(V)],flush=True)
                raise ArithmeticError
            return True
        j=max(bits(choices),key=lambda i:(int(w[i])*((V&comp[i]).bit_count()+1),-i))
        return (prove(V&~bb[j],P,depth-1,stats) and
                prove((V&~comp[j])|bb[j],P|bb[j],depth-1,stats))
    rng=np.random.default_rng(16);remaining=[]
    for lo,hi in [(5,8),(7,9)]:
        D=seeds(lo,hi);keys=list(D);rng.shuffle(keys);rest=[];stats=Counter()
        for V,P in keys:
            if not prove(V,P,0,stats):rest.append((V,P))
        print('ranks',lo,hi,'root seeds',len(keys),'certified',len(keys)-len(rest),
              'unresolved',len(rest),'elapsed',round(monotonic()-start,2),flush=True)
        remaining.append(rest)
    for depth in (2,5,10,20):
        nextrem=[]
        for rest in remaining:
            un=[];stats=Counter()
            for j,(V,P) in enumerate(rest):
                if monotonic()-start>242:
                    un.extend(rest[j:]);break
                if not prove(V,P,depth,stats):un.append((V,P))
            print('depth',depth,'input',len(rest),'now unresolved',len(un),
                  'nodes/prunes',dict(stats),'elapsed',round(monotonic()-start,2),flush=True)
            nextrem.append(un)
        remaining=nextrem
        if not any(remaining) or monotonic()-start>242:break

with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'rows.c';so=Path(d)/'rows.so';c.write_text(C)
    subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```

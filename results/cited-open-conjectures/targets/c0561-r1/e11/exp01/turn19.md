```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from math import gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

# Close the eight translation-only, two-off-orbit cases from turn 18.
# Use the exact objective lattice, complement equivalence, and larger
# mixtures of shift orders. Numerical optimizers only propose integer
# mixtures; the certificate is evaluated in integer arithmetic.
C = r'''
#include <stdint.h>
typedef uint64_t U;
static U half[6],low[1024],seven[1024];
void init(void){
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)low[i>>6]|=(U)1<<(i&63);if(k==7)seven[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int t=0;t<64;t++)if(!(t>>j&1))half[j]|=(U)1<<t;
}
void rows(uint8_t *ok,uint16_t *idx,int *ren,int ng,int no,int *out){
 for(int h=0;h<no;h++,out+=ng+1){
  uint16_t *id=idx+(h/2)*65536;int flip=(h&1)?65535:0;U z[1024];
  for(int k=0;k<1024;k++){
   U a=0;for(int t=0;t<64;t++)a|=(U)ok[id[(64*k+t)^flip]]<<t;
   for(int j=0;j<6;j++){int d=1<<j;a=((a|(a>>d))&half[j])|((a&(a<<d))&~half[j]);}
   z[k]=a;
  }
  for(int j=0;j<10;j++){int d=1<<j;
   for(int k=0;k<1024;k+=2*d)for(int t=0;t<d;t++){
    U a=z[k+t],b=z[k+t+d];z[k+t]=a|b;z[k+t+d]=a&b;}}
  for(int k=0;k<1024;k++){
   out[0]+=__builtin_popcountll(z[k]&low[k]);U a=z[k]&seven[k];
   while(a){out[1+ren[id[64*k+__builtin_ctzll(a)]]]++;a&=a-1;}}
 }
}
'''
def run(lib):
    start=monotonic(); deadline=start+247
    P=ct.c_void_p
    lib.rows.argtypes=[P,P,P,ct.c_int,ct.c_int,P];lib.rows.restype=None;lib.init()
    def ptr(a):return P(a.ctypes.data)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def extend(v):
        if len(v)==16:yield v;return
        for b in range(1,16):
            if b not in v:yield from extend(v+[b^x for x in v])
    def tabs(pm):
        T=[]
        for off in (0,8):
            v=np.zeros((256,len(pm)),dtype=np.uint16)
            for t in range(1,256):v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
            T.append(v)
        return T
    def img(s,T):return T[0][s&255]|T[1][s>>8]
    T=tabs(np.array([np.arange(16)^b for b in range(16)]))
    NT=tabs(np.array(list(extend([0])),dtype=np.int32))
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s,T));oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);rk=np.array([s.bit_count() for s in reps]);w=np.array(w,dtype=np.int32)
    seven=np.flatnonzero(rk==7);eight=np.flatnonzero(rk==8)
    assert np.all(w[seven]==16)
    can=np.array([oid[img(s,NT)].min() for s in reps])
    norm=np.flatnonzero(can==np.arange(n)).tolist()
    def act(i,js):
        s=reps[i];return oid[NT[0][s&255,js]|NT[1][s>>8,js]]
    stab={i:np.flatnonzero(oid[img(reps[i],NT)]==i) for i in norm}
    def mask(it):return sum(1<<int(i) for i in it)
    def bits(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x^=b
    RM=mask(eight)
    comp=[mask(np.unique(np.r_[oid[sub(s)],oid[s|sub(65535^s)]])) for s in reps]
    wc=[(int(v),mask(np.flatnonzero(w==v))) for v in set(w)]
    def mass(V):return sum(v*(V&q).bit_count() for v,q in wc)
    def vec(V):
        return np.unpackbits(np.frombuffer(V.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n].copy()
    def classes(fix):
        ren=np.zeros(n,dtype=np.int32)
        _,ix=np.unique([act(int(j),fix).min() for j in seven],return_inverse=True)
        ren[seven]=ix
        ws=np.bincount(ix,weights=w[seven]).astype(np.int64)
        return ren,ws
    rng=np.random.default_rng(11618)
    def orders(count,first=False):
        p=np.array([np.arange(16) if i==0 and first else rng.permutation(16)
                    for i in range(count)])
        a=np.zeros((count,65536),dtype=np.uint16)
        for j in range(16):a[:,1<<j:2<<j]=a[:,:1<<j]|(1<<p[:,j,None])
        return oid[a].astype(np.uint16)
    first=orders(128,True)
    def rows(V,cl,idx):
        ren,ws=cl
        o=np.zeros((2*len(idx),1+len(ws)),dtype=np.int32)
        lib.rows(ptr(vec(V)),ptr(idx),ptr(ren),len(ws),len(o),ptr(o))
        return o
    def score(l,A,ws,z):
        den=int(z.sum())
        assert den>0
        return (10*int(z@l)-80080*den+
                int(np.maximum(0,10*(z@A)-3*den*ws).sum()))//den
    def fast(V,cl,target):
        ren,ws=cl;u=10*(mass(V)-8008)
        if u<=target:return u
        O=rows(V,cl,first)
        for q in (2,16,64,256):
            l=O[:q,0].astype(np.int64);A=O[:q,1:].astype(np.int64)
            u=min(u,score(l,A,ws,np.ones(q,dtype=np.int64)),
                  int((10*l-80080+np.maximum(0,10*A-3*ws).sum(axis=1)).min()))
            if u<=target:return u
            if q>=16:
                g=len(ws)
                sol=linprog(np.r_[l,np.ones(g)],A_ub=np.hstack((A.T,-np.eye(g))),
                            b_ub=.3*ws,A_eq=np.r_[np.ones(q),np.zeros(g)][None,:],
                            b_eq=[1],bounds=(0,None),method='highs')
                if sol.success:
                    u=min(u,score(l,A,ws,np.rint(sol.x[:q]*1000000).astype(np.int64)))
                    if u<=target:return u
        return u
    singles={}
    for i in norm:
        if rk[i]!=8:singles[i]=fast((RM&~comp[i])|(1<<i),classes(stab[i]),-160)
    residual=[];cc=Counter()
    for i,ui in singles.items():
        if ui+160<=0:continue
        for j in range(n):
            if rk[j]==8 or i>can[j] or comp[i]>>j&1:continue
            if min(ui+10*int(w[j]),singles[int(can[j])]+10*int(w[i]))<=0:continue
            V=(RM&~(comp[i]|comp[j]))|(1<<i)|(1<<j)
            if mass(V)<=8008:continue
            a=act(j,stab[i])
            if a.min()!=j:continue
            fix=stab[i][a==j];cl=classes(fix);ub=fast(V,cl,0)
            cc['tested']+=1
            if ub<=0:cc['nonpositive']+=1;continue
            step=reduce(gcd,(10*int(w[k]) for k in bits(RM&V)),48)
            residue=10*(int(w[i])+int(w[j])-8008)%step
            firstpos=residue or step
            if ub<firstpos:cc['lattice exclusion']+=1;continue
            def paircode(s,t):
                x=oid[img(s,NT)];y=oid[img(t,NT)]
                return int((np.minimum(x,y)*n+np.maximum(x,y)).min())
            key=min(paircode(reps[i],reps[j]),paircode(65535^reps[i],65535^reps[j]))
            residual.append((key,i,j,V,fix,cl,ub,firstpos))
    print('replay',dict(cc),'surviving pairs before complement quotient',
          [(hex(reps[i]),hex(reps[j]),ub,minpos) for _,i,j,V,fix,cl,ub,minpos in residual],
          flush=True)
    bykey={}
    for c in residual:bykey.setdefault(c[0],[]).append(c)
    def direct(V):
        F=np.flatnonzero(vec(V)[oid]);out=[]
        for J in (seven,eight):
            h=0
            for i in J:
                hits=np.zeros(65536,dtype=np.uint8);hits[F&reps[i]]=1
                if int(hits.sum())==1<<int(rk[i]):h+=int(w[i])
            out.append(h)
        return len(F),*out,10*(len(F)-8008)-3*out[0]

    # Entropic dual search over face coefficients in [0,1]. Its softmax
    # supplies a primal mixture, NOT an upper bound until score() checks it.
    def improve(O,ws,target,ub,limit):
        l=O[:,0].astype(np.int64);A=O[:,1:].astype(np.int64)
        R=np.ascontiguousarray(10*A-3*ws,dtype=float);b=10.*l-80080
        y=np.full(len(ws),.5)
        for tau in (4.,.7,.12,.025):
            if monotonic()>limit:break
            def fun(x):
                z=-(b+R@x)/tau;f=logsumexp(z);p=np.exp(z-f)
                return tau*f,-(p@R)
            sol=minimize(fun,y,jac=True,bounds=[(0,1)]*len(y),method='L-BFGS-B',
                         options={'maxiter':160,'ftol':1e-12,'gtol':1e-7,'maxcor':8})
            y=sol.x;v=-(b+R@y)/tau;p=np.exp(v-logsumexp(v))
            u=score(l,A,ws,np.rint(p*100000000).astype(np.int64))
            ub=min(ub,u)
            if ub<target:return ub
        if monotonic()+1<limit and len(O)<=2048:
            g=len(ws);q=len(l)
            sol=linprog(np.r_[l,np.ones(g)],A_ub=np.hstack((A.T,-np.eye(g))),
                        b_ub=.3*ws,A_eq=np.r_[np.ones(q),np.zeros(g)][None,:],
                        b_eq=[1],bounds=(0,None),method='highs-ipm',
                        options={'time_limit':min(6.,limit-monotonic())})
            if sol.success:
                ub=min(ub,score(l,A,ws,np.rint(sol.x[:q]*100000000).astype(np.int64)))
        return ub
    todo=[]
    for group in bykey.values():
        key,i,j,V,fix,cl,ub,minpos=group[0]
        d=direct(V)
        assert not (d[2]==0 and d[3]>0) and all(not (comp[k]&V&~(1<<k)) for k in bits(V))
        print('representative',hex(reps[i]),hex(reps[j]),'multiplicity',len(group),
              'exact envelope (size,h7,h8,Delta)',d,'face classes',len(cl[1]),flush=True)
        todo.append([group,rows(V,cl,first),ub])
    for q in (512,1024,2048,4096,8192):
        if not todo or monotonic()>deadline-45:break
        old=len(todo[0][1])
        acc=[[] for _ in todo]
        for k in range(0,(q-old)//2,32):
            idx=orders(min(32,(q-old)//2-k))
            for z,(group,O,ub) in enumerate(todo):
                key,i,j,V,fix,cl,_,minpos=group[0]
                acc[z].append(rows(V,cl,idx))
        nxt=[]
        for (group,O,ub),extra in zip(todo,acc):
            key,i,j,V,fix,cl,_,minpos=group[0]
            O=np.concatenate([O]+extra)
            ub=improve(O,cl[1],minpos,ub,min(deadline-35,monotonic()+12))
            print('orders',q,'pins',hex(reps[i]),hex(reps[j]),'integer upper',ub,
                  'first positive value',minpos,'elapsed',round(monotonic()-start,2),flush=True)
            if ub>=minpos:nxt.append([group,O,ub])
        todo=nxt

    # Fallback: any 8-face lacks a trace. If available, use a face for
    # which the pins themselves supply both extremes. Otherwise use a
    # self-complementary orbit so the two extreme options cost the same
    # selected orbit. For each option exclude every exact trace provider.
    pending=0
    for group,O,ub in todo:
        key,i,j,V,fix,cl,_,minpos=group[0];pins=(1<<i)|(1<<j)
        best=None
        for t in eight:
            s=reps[t];other=int(oid[65535^s])
            extreme=[bool(pins&mask(np.unique(oid[sub(65535^s)]))),
                     bool(pins&mask(np.unique(oid[s|sub(65535^s)])))]
            if not all(extreme) and (other!=t or not V>>int(t)&1):continue
            st=(sum(extreme),int(w[t]),int(np.count_nonzero(act(int(t),fix)==t)))
            if best is None or st>best[0]:best=st,s
        if best is None:pending+=len(group);continue
        s=best[1];ex=sub(65535^s);children=set()
        for t in sub(s):
            cut=mask(np.unique(oid[t|ex]))
            if not cut&pins:children.add(V&~cut)
        maximal=[]
        for Z in sorted(children,key=int.bit_count,reverse=True):
            if not any(Z&~Q==0 for Q in maximal):maximal.append(Z)
        passed=0
        for Z in maximal:
            if monotonic()>deadline:break
            # Retain exactly those pin-pair stabilizer elements that
            # preserve the child universe. A subgroup suffices.
            f=fix.copy()
            for a in bits(V&~Z):
                im=act(a,f)
                f=f[np.fromiter((not(Z>>int(v)&1) for v in im),dtype=bool,count=len(im))]
            c=classes(f);u=fast(Z,c,minpos-1)
            if u>=minpos:break
            passed+=1
        print('missing trace split on',hex(s),'certified',passed,'of',len(maximal),
              'pins',hex(reps[i]),hex(reps[j]),flush=True)
        if passed!=len(maximal):pending+=len(group)
    print('translation-only main rank 8 plus two arbitrary distinct off-orbits:',
          'unresolved original pairs',pending,'seconds',round(monotonic()-start,2),flush=True)
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'rows.c';so=Path(d)/'rows.so';c.write_text(C)
    subprocess.run(['cc','-O3','-march=native','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    with threadpool_limits(limits=1):
        run(ct.CDLL(str(so)))
```

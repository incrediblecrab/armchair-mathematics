```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb, prod, factorial
import os, struct, subprocess, time
for var in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from sympy import isprime

start=time.monotonic()
tmp=TemporaryDirectory(prefix="gs17-")
wd=Path(tmp.name)
@cache
def parts(n,c):
    return ((),) if not n else tuple((a,)+p for a in range(min(c,n),0,-1) for p in parts(n-a,a))
P=[parts(n,n) for n in range(18)]
sh=[p for pp in P for p in reversed(pp)]
@cache
def pre(p): return tuple(accumulate(p+(0,)*(17-len(p))))
def dom(p,u): return all(x>=y for x,y in zip(pre(p),pre(u)))
@cache
def cells(p):
    return {(i,j):(v-1-j,sum(x>j for x in p[i+1:])) for i,v in enumerate(p) for j in range(v)}
@cache
def cf(p): return Counter((a,l+1) for a,l in cells(p).values())
@cache
def bf(p): return Counter((0,j) for m in Counter(p).values() for j in range(1,m+1))
@cache
def hstr(p):
    out={}
    for z in product(*(range(v,p[i+1]-1 if i+1<len(p) else -1,-1) for i,v in enumerate(p))):
        v=tuple(x for x in z if x)
        cols={j for x,y in zip(p,z) for j in range(y+1,x+1)}
        hl=tuple(m for j,m in Counter(v).items() if j not in cols and j+1 in cols)
        out.setdefault(sum(p)-sum(v),[]).append((v,hl))
    return out
def add(x,y,sgn=1,j=0):
    x.extend([0]*max(0,len(y)+j-len(x)))
    for i,c in enumerate(y,j): x[i]+=sgn*c
E={():{():(1,)}}; deg={():0}; height=1
for n in range(1,18):
    par={}
    for g in P[n]:
        for a,L in hstr(g).items():
            for v,_ in L: par.setdefault((a,v),[]).append(g)
    for p in P[n]:
        row={}
        for u in P[n]:
            if not dom(p,u): continue
            a,v=u[0],u[1:]; w=[]
            for tau,hl in hstr(p).get(a,()):
                if v not in E[tau]: continue
                z=list(E[tau][v])
                for j in hl: add(z,z.copy(),-1,j)
                add(w,z)
            for g in par[a,v]:
                if g in row: add(w,row[g],-1)
            while w and not w[-1]: w.pop()
            if w: row[u]=w
        assert row[p]==[1]
        E[p]=row; deg[p]=max(map(len,row.values()))-1
        height=max(height,sum(sum(map(abs,w))*(factorial(n)//prod(a+l+1 for a,l in cells(v).values()))
                              for v,w in row.items()))
assert height==1519899828
del E
@cache
def pred(g,r):
    lev=list(Counter(g).items()); out=[]
    for ds in product(*(range(min(m,r)+1) for j,m in lev)):
        if sum(ds)==r:
            out.append(tuple(x for (j,m),d in zip(lev,ds) for x in (j,)*(m-d)+(j-1,)*d if x))
    return out
@cache
def vp(g,v):
    rows={i for i,x in enumerate(g) if i>=len(v) or x!=v[i]}
    cols={g[i]-1 for i in rows}; z=Counter()
    for (i,j),(a,l) in cells(v).items():
        if j in cols and i not in rows:
            A,L=cells(g)[i,j]
            z[A,L+1]+=1; z[A+1,L]-=1; z[a,l+1]-=1; z[a+1,l]+=1
    return tuple((a,b,e) for (a,b),e in z.items() if e)
ops={}; idx={}; meta=[]; pairs=[]
def op(c):
    k=tuple(sorted((a,b,e) for (a,b),e in c.items() if e))
    return ops.setdefault(k,len(ops))
def pack(*x): return struct.pack("<"+"i"*len(x),*x)
with (wd/"edges").open("wb") as f:
    for p in sh:
        n=sum(p); r=len(p); old=tuple(x-1 for x in p if x>1)
        A=sum(comb(x,2) for x in p); T=sum(i*x for i,x in enumerate(p)); sec=[]
        if n:
            for g in P[n]:
                if g==p or old not in pred(g,r): continue
                c=cf(p).copy(); c.subtract(cf(g))
                for a,b,e in vp(g,old): c[a,b]+=e
                sec.append((g,op(c)))
        for u in reversed(P[n]):
            if not dom(p,u): continue
            ix=len(meta); idx[p,u]=ix; ed=[]
            if n:
                for v in pred(u,r):
                    src=idx.get((old,v))
                    if src is None: continue
                    c=cf(p).copy(); c.subtract(cf(old)); c.update(bf(v)); c.subtract(bf(u))
                    for a,b,e in vp(u,v):
                        if a==0: c[a,b]+=e
                    ed.append((src,op(c),1))
                for g,o in sec:
                    if (g,u) in idx: ed.append((idx[g,u],o,-1))
                    else: assert not dom(g,u)
            assert all(i<ix for i,_,_ in ed)
            f.write(pack(len(ed),*(x for e in ed for x in e)))
            meta.append((A,T+deg[u],n))
            if n==17: pairs.append((p,u))
Dmax={k:max(k*a+b for a,b,n in meta if n==17) for k in (2,3)}
with (wd/"layout").open("wb") as f:
    f.write(pack(len(meta),len(ops),Dmax[2],Dmax[3]))
    for row in meta: f.write(pack(*row))
    for k in ops: f.write(pack(len(k),*(x for e in k for x in e)))
(wd/"s.cpp").write_text(r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=uint32_t;
struct Term{int a,b,e;};struct Entry{int A,B,n;vector<U>c;};
int rd(FILE*f){int x;if(fread(&x,4,1,f)!=1)abort();return x;}
void apply(vector<U>&v,int A,int B,Term f){
 int w=B+1,a=f.a,b=f.b;if(a>A||b>B)return;
 for(int h=0;h<abs(f.e);h++){
  if(f.e>0){
   for(int i=A;i>=a;i--){U*x=&v[i*w],*y=&v[(i-a)*w];for(int j=B;j>=b;j--)x[j]-=y[j-b];}
  }else{
   for(int i=a;i<=A;i++){U*x=&v[i*w],*y=&v[(i-a)*w];for(int j=b;j<=B;j++)x[j]+=y[j-b];}
  }
 }
}
int main(){
 FILE*l=fopen("layout","rb"),*f=fopen("edges","rb"),*o[2]={fopen("d2","wb"),fopen("d3","wb")};
 int N=rd(l),M=rd(l),mx[2]={rd(l),rd(l)};vector<Entry> es(N);
 for(auto&e:es){e.A=rd(l);e.B=rd(l);e.n=rd(l);}
 vector<vector<Term>> ops(M);for(auto&o:ops){int k=rd(l);while(k--)o.push_back({rd(l),rd(l),rd(l)});}
 vector<U> tmp;
 for(int ix=0;ix<N;ix++){
  auto&e=es[ix];int A=e.A,B=e.B,w=B+1,sz=(A+1)*w;
  e.c.assign(sz,0);if(!ix)e.c[0]=1;
  int k=rd(f);while(k--){
   int src=rd(f),op=rd(f),sign=rd(f);auto&s=es[src];tmp.assign(sz,0);
   for(int a=0;a<=min(A,s.A);a++)memcpy(&tmp[a*w],&s.c[a*(s.B+1)],4*(min(B,s.B)+1));
   for(Term h:ops[op])apply(tmp,A,B,h);
   if(sign==1)for(int j=0;j<sz;j++)e.c[j]+=tmp[j];else for(int j=0;j<sz;j++)e.c[j]-=tmp[j];
  }
  long long norm=0;for(U x:e.c)norm+=llabs((int32_t)x);assert(norm<=1519899828);
  if(e.n==17)for(int k=2;k<=3;k++){
   vector<int32_t>d(mx[k-2]+1);
   for(int a=0;a<=A;a++)for(int b=0;b<=B;b++)d[a*k+b]+=(int32_t)e.c[a*w+b];
   assert(fwrite(d.data(),4,d.size(),o[k-2])==d.size());
  }
 }
}
''')
subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=wd,check=True)
subprocess.run(["./run"],cwd=wd,check=True)
assert len(pairs)==35946
raw={k:np.memmap(wd/f"d{k}",dtype="<i4",mode="r",shape=(len(pairs),Dmax[k]+1)) for k in (2,3)}
print("Pieri results ready. Degrees bounded by",Dmax,"elapsed",round(time.monotonic()-start,1),flush=True)

# Independent Gram-Schmidt in Schur order, with characters by rim-hook removal.
@cache
def remove(p,j):
    L=len(p); beta=[a+L-1-i for i,a in enumerate(p)]
    out=[]
    for i,b in enumerate(beta):
        v=b-j
        if v<0 or v in beta: continue
        bs=sorted(beta[:i]+beta[i+1:]+[v],reverse=True)
        nu=tuple(x for h,c in enumerate(bs) if (x:=c-L+1+h))
        out.append((nu,(-1)**sum(v<c<b for c in beta)))
    return out
@cache
def char(p,rho):
    if not rho: return int(not p)
    return sum(s*char(v,rho[1:]) for v,s in remove(p,rho[0]))
Q=list(reversed(P[17])); N=len(Q); idq={p:i for i,p in enumerate(Q)}
rr,cc=map(np.array,zip(*((idq[p],idq[u]) for p,u in pairs)))
mask=np.zeros((N,N),bool);mask[rr,cc]=True
chars=np.array([[char(p,rho) for rho in Q] for p in Q],dtype=np.int64)
Z=np.array([prod(a**m*factorial(m) for a,m in Counter(p).items()) for p in Q],dtype=np.int64)
assert np.array_equal(chars.T@chars,np.diag(Z))
pad=lambda x: list(x)+[0]*(17-len(x))
parts17=np.array([pad(p) for p in Q])
bexp=np.array([pad([j for m in Counter(p).values() for j in range(1,m+1)]) for p in Q])
cexp={k:np.array([[k*a+l+1 for a,l in cells(p).values()] for p in Q]) for k in (2,3)}
primes=(65521,65519)
assert all(isprime(p) for p in primes) and prod(primes)>2*height

# Batched block LDL^T returns both the change of basis and its inverse.
# Each multiplication has inner dimension <= max(N,max(Dmax)+1);
# centered residues and integral binary64 intermediates make it exact.
assert max(N,max(Dmax.values())+1)*max(primes)**2 < 2**53
def cen(a,p): return a-np.rint(a/p)*p
def ldlt(g,p,invs):
    h,n,_=g.shape
    if n<=16:
        l=np.broadcast_to(np.eye(n),(h,n,n)).copy(); li=l.copy()
        d=np.empty((h,n)); di=d.copy()
        for i in range(n):
            d[:,i]=g[:,i,i]
            assert np.all(d[:,i]!=0)
            di[:,i]=invs[d[:,i].astype(np.int64)%p]
            if i:
                li[:,i:i+1,:i]=-cen(l[:,i:i+1,:i]@li[:,:i,:i],p)
            if i+1<n:
                y=cen(g[:,i+1:,i]*di[:,i,None],p)
                l[:,i+1:,i]=y
                g[:,i+1:,i+1:]=cen(g[:,i+1:,i+1:]-y[:,:,None]*g[:,None,i,i+1:],p)
        return l,li,d,di
    j=n//2
    l1,i1,d1,di1=ldlt(g[:,:j,:j],p,invs)
    w=cen(g[:,j:,:j]@i1.swapaxes(1,2),p)
    l21=cen(w*di1[:,None,:],p)
    l2,i2,d2,di2=ldlt(cen(g[:,j:,j:]-w@l21.swapaxes(1,2),p),p,invs)
    l=np.zeros_like(g);li=np.zeros_like(g)
    l[:,:j,:j]=l1;l[:,j:,j:]=l2;l[:,j:,:j]=l21
    li[:,:j,:j]=i1;li[:,j:,j:]=i2;li[:,j:,:j]=-cen(i2@cen(l21@i1,p),p)
    return l,li,np.concatenate([d1,d2],axis=1),np.concatenate([di1,di2],axis=1)
def factors(values,indices,p):
    z=np.ones((len(values),len(indices)))
    for v in indices.T: z=cen(z*values[:,v],p)
    return z

for prime in primes:
    inv=np.array([0]+[pow(i,-1,prime) for i in range(1,prime)],dtype=np.float64)
    inv=cen(inv,prime)
    zi=inv[Z%prime]
    X=cen((chars%prime).astype(np.float64),prime)
    ds={k:cen(raw[k].astype(np.float64),prime) for k in (2,3)}
    T=[]; x=2
    while len(T)<max(Dmax.values())+1:
        if all(pow(x,i,prime)!=1 for i in range(1,69)): T.append(x)
        x+=1
    counts={2:0,3:0}
    for lo in range(0,len(T),12):
        ts=np.array(T[lo:lo+12],dtype=np.float64)
        powers=np.ones((len(ts),max(Dmax.values())+1))
        for j in range(1,powers.shape[1]): powers[:,j]=cen(powers[:,j-1]*ts,prime)
        hook=cen(1-powers[:,:69],prime);hook[:,0]=1
        hinv=inv[hook.astype(np.int64)%prime]
        ib=factors(hinv,bexp,prime)
        def gs(v):
            w=cen(zi*factors(v,parts17,prime),prime)
            g=cen((cen(X[None,:,:]*w[:,None,:],prime))@X.T,prime)
            return ldlt(g,prime,inv)
        L0=gs(hinv)[0]
        for k in (2,3):
            h=min(len(ts),Dmax[k]+1-lo)
            if h<=0: continue
            v=1+powers[:,:18]
            if k==3: v=v+powers[:,0:35:2]
            v[:,0]=1
            ik=gs(cen(v,prime))[1]
            monic=cen(ik@L0,prime)
            assert not np.any(monic[:,~mask])
            c=factors(hook,cexp[k],prime)
            D=cen(cen(c[:,:,None]*monic,prime)*ib[:,None,:],prime)
            expected=cen(ds[k]@powers[:h,:Dmax[k]+1].T,prime).T
            mismatch=np.argwhere(D[:h,rr,cc]!=expected)
            if len(mismatch):
                j,i=map(int,mismatch[0])
                raise AssertionError((prime,k,int(ts[j]),pairs[i],D[j,rr[i],cc[i]],expected[j,i]))
            counts[k]+=h
    assert counts=={k:d+1 for k,d in Dmax.items()}
    print("prime",prime,"distinct nonsingular point counts",counts,"all entries matched; elapsed",
          round(time.monotonic()-start,1),flush=True)
    del ds
print("exact two-prime polynomial comparisons:",2*len(pairs),"CRT modulus:",prod(primes),
      "twice coefficient bound:",2*height)
```

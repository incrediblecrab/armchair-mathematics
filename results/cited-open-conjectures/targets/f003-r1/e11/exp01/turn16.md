```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess
import numpy as np
from sympy import Matrix, ilcm

# Co1: count directly in the full group for the two involution types
# whose explicit collisions in turn 13 did not yet have exact coefficients.
# Include even-order h. If C has lift square sI, then c,ch both in C
# implies c h c^-1 = h^-1 in Co0, with NO minus sign.
start=monotonic()
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
basis=[(poly<<i)|(1<<23) for i in range(12)]
code={0}
for w in basis: code.update([w^z for z in code])
pieces=[]
for i,j in combinations(range(24),2):
    a=np.zeros((4,24),dtype=np.int16)
    a[:,i]=[4,4,-4,-4]; a[:,j]=[4,-4,4,-4]
    pieces.append(a)
sg=np.array([s for s in product((1,-1),repeat=8) if np.prod(s)==1],dtype=np.int16)
for w in sorted(code):
    if w.bit_count()==8:
        a=np.zeros((128,24),dtype=np.int16)
        a[:,[j for j in range(24) if w>>j&1]]=2*sg
        pieces.append(a)
sg=1-2*np.array([[w>>j&1 for j in range(24)] for w in sorted(code)],dtype=np.int16)
for j in range(24):
    a=sg.copy(); a[:,j]*=-3; pieces.append(a)
V=np.concatenate(pieces)
assert V.shape==(196560,24)
del pieces
Id=np.eye(24,dtype=np.int64)
L=np.ascontiguousarray(np.vstack([4*(Id[:-1]-Id[-1]),4*(Id[-2]+Id[-1]),
    [[2*(w>>j&1) for j in range(24)] for w in basis],[-3]+[1]*23]),dtype=np.int16)
cw=np.zeros(1<<24,dtype=np.uint8)
cw[list(code)]=1

src=r'''
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <chrono>
using S=int16_t;using L=int64_t;
struct Engine{
 const S *V,*X,*perm,*lat;
 const L *nu;
 const int *off,*ids,*pos,*exp;
 const uint8_t *code;
 int ns,nlat,sgn,tr,central;
 L den,count=0,work=0,leaves=0;
 bool timed=false,found=false;
 std::chrono::steady_clock::time_point cutoff;
 alignas(32) S Y[24][24];
 int dot(const S *a,const S *b){
     int z=0;for(int j=0;j<24;j++)z+=int(a[j])*b[j];return z;
 }
 void leaf(){
     ++leaves;L Z[24][24];int trace=0,traceh=0;
     for(int i=0;i<24;i++)for(int j=0;j<24;j++){
         L v=0;for(int l=0;l<24;l++)v+=nu[24*i+l]*Y[l][j];
         if(v%den || std::abs(v)>8*den)return;
         Z[i][j]=v/den;
     }
     for(int i=0;i<24;i++){
         trace+=Z[i][i];
         traceh+=Z[i][perm[24+i]];
         for(int j=0;j<24;j++){
             if(Z[i][j]!=sgn*Z[j][i])return;
             L v=0;for(int l=0;l<24;l++)v+=Z[i][l]*Z[j][l];
             if(v!=64*(i==j))return;
         }
     }
     if(std::abs(trace)!=8*tr || (!central && std::abs(traceh)!=8*tr))return;
     // Verify the actual intertwining relation, independently of pruning.
     int inv[24];for(int i=0;i<24;i++)inv[perm[24+i]]=i;
     // perm[1] used while growing Y equals p (central) or p^-1
     // (inverting). Thus the source permutation is p = perm[+/-1].
     for(int i=0;i<24;i++)for(int j=0;j<24;j++){
         int pi=central?inv[i]:perm[24+i];
         if(Z[pi][j]!=Z[i][perm[24+j]])return;
     }
     for(int k=0;k<nlat;k++){
         int sum=0,m=0;unsigned word=0;
         for(int j=0;j<24;j++){
             int a=0;for(int i=0;i<24;i++)a+=lat[24*k+i]*Z[i][j];
             if(a%8)return;
             a/=8;
             if(j==0)m=a&1;
             if((a&1)!=m)return;
             sum+=a;if(((a-m)/2)&1)word|=1u<<j;
         }
         if((sum-4*m)%8 || !code[word])return;
     }
     ++count;if(central)found=true;
 }
 void dfs(int k){
     if(found||timed)return;
     if(k==ns){leaf();return;}
     int b=pos[k],end=pos[k+1];
     const S *x=X+24*b;
     int target[24],symm[24];
     for(int i=0;i<b;i++){
         target[i]=dot(x,X+24*i);
         symm[i]=sgn*dot(x,Y[i]);
     }
     for(int t=off[k];t<off[k+1];t++){
         if((++work&65535)==0 && std::chrono::steady_clock::now()>=cutoff){timed=true;return;}
         const S *y=V+24*ids[t];bool ok=true;
         for(int i=0;i<b;i++)
             if(dot(y,Y[i])!=target[i] || dot(y,X+24*i)!=symm[i]){ok=false;break;}
         if(!ok)continue;
         for(int j=b;j<end && ok;j++){
             auto P=perm+24*exp[j];auto yj=Y[j];auto xj=X+24*j;
             for(int z=0;z<24;z++)yj[z]=y[P[z]];
             for(int i=0;i<=j;i++){
                 if(dot(yj,X+24*i)!=sgn*dot(xj,Y[i])
                    || dot(yj,Y[i])!=dot(xj,X+24*i)){ok=false;break;}
             }
         }
         if(ok)dfs(k+1);
         if(found||timed)return;
     }
 }
};
extern "C" int scan(const S* V,const S* X,const S* perm,const S* lat,const L* nu,
 const int* off,const int* ids,const int* pos,const int* exp,const uint8_t* code,
 int stages,int lrows,int sign,int trace,int central,L den,int ms,L* out){
 Engine g{V,X,perm,lat,nu,off,ids,pos,exp,code,stages,lrows,sign,trace,central,den};
 g.cutoff=std::chrono::steady_clock::now()+std::chrono::milliseconds(ms);
 g.dfs(0);out[0]=g.count;out[1]=g.work;out[2]=g.leaves;return !g.timed;
}
'''

def uniq(Z):
    Z=np.ascontiguousarray(Z)
    rows=Z.view(np.dtype((np.void,Z.shape[1]*Z.itemsize))).ravel()
    _,fst,c,sz=np.unique(rows,return_index=True,return_inverse=True,return_counts=True)
    return fst,c.ravel(),sz
def extend(rows,x):
    x=x.astype(np.int64)%65521
    for j,u in rows: x=(x-x[j]*u)%65521
    nz=np.flatnonzero(x)
    if not len(nz): return False
    j=int(nz[0]); rows.append((j,x*pow(int(x[j]),-1,65521)%65521));return True

def prep(p):
    P=[np.arange(24)]; u=p
    while not np.array_equal(u,P[0]): P.append(u);u=u[p]
    n=len(P)
    for w in basis:
        assert sum(1<<int(p[i]) for i in range(24) if w>>i&1) in code
    sig=np.stack([np.sum(V*V[:,q],axis=1,dtype=np.int16) for q in P[1:n//2+1]],axis=1)
    fst,tag,_=uniq(sig)
    pool=np.unique(np.r_[fst,np.random.default_rng(n).integers(0,len(V),3000)])
    X=[];rows=[];ex=[];off=[0];pos=[0];ids=[]
    while len(X)<24:
        _,idx,cnt=uniq(np.column_stack([tag]+[V@x for x in X]).astype(np.int32))
        order=pool[np.argsort(cnt[idx[pool]],kind="stable")]
        best=None;gain=0;tied=0
        for j in order:
            m=int(cnt[idx[j]])
            if best is not None and (m>best[0] or tied>32):break
            rr=rows.copy(); js=[]; xx=[]
            for e,q in enumerate(P):
                x=V[j,q]
                if extend(rr,x): js.append(e);xx.append(x)
            if not js:continue
            tied+=1
            if len(js)>gain:best=(m,j,js,xx,rr);gain=len(js)
        assert best is not None
        _,j,js,xx,rows=best
        # The first orbit vector must be the source root used for pruning.
        assert js[0]==0
        ids.extend(np.flatnonzero(tag==tag[j]).tolist());off.append(len(ids))
        X.extend(xx);ex.extend(js);pos.append(len(X))
    X=np.ascontiguousarray(X,dtype=np.int16)
    R=8*Matrix(X.tolist()).inv()
    den=int(ilcm(*[z.q for z in R]))
    nu=np.array((den*R).tolist(),dtype=np.int64)
    assert np.array_equal(nu@X,8*den*Id) and np.max(np.abs(nu))*96<2**60
    return P,X,nu,den,*[np.array(x,dtype=np.int32) for x in (off,ids,pos,ex)]

tests=[
    ("M24-8A","BKPEGXTSIQJMLUFHRNCVAOWD"),
    ("M24-6A","BAGEFJMLITDWXUNQPRVKOCHS"),
    ("M24-5A","GBRVEUDXJOPAHFTMQNISCLWK"),
    ("M24-6B","OMAPXHNETCFKGWIRSQUJDBVL"),
    ("M24-10A","HQTKWJXGFUVMAICLBSNROPED"),
    ("M24-4C","FPKGCTQJELIORSHNVWBXMDUA"),
    ("M24-11A","IMJNSUKTPFADXHOEBLQWRVCG"),
    ("M24-4B","QPFGMXJURSCOTWLABIDVHENK"),
    ("M24-3B","USHXBKITWRVQJDLAOMECPFGN"),
    ("M24-3A","ABRTSEWVIGCLHNQPUKFXOMJD")]
wanted={(1,8),(-1,0)}
with TemporaryDirectory() as d:
    srcfile=Path(d)/"count.cpp";libfile=Path(d)/"count.so"
    srcfile.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(srcfile),"-o",str(libfile)],check=True)
    lib=ct.CDLL(str(libfile));fn=lib.scan;fn.restype=ct.c_int
    fn.argtypes=[ct.c_void_p]*10+[ct.c_int]*5+[ct.c_int64,ct.c_int,ct.c_void_p]
    for name,st in tests:
        if not wanted or monotonic()-start>258:break
        p=np.array([ord(c)-65 for c in st])
        P,X,nu,den,off,ids,pos,ex=prep(p)
        print(name,"order",len(P),"orbit-basis increments",np.diff(pos).tolist(),flush=True)
        for t in sorted(wanted.copy()):
            for mode in (1,0):
                ms=int(1000*min(17 if mode else 42,270-(monotonic()-start)))
                if ms<100:break
                direction=1 if mode else -1
                perm=np.array([P[(direction*i)%len(P)] for i in range(len(P))],dtype=np.int16)
                out=np.zeros(3,dtype=np.int64)
                done=fn(*[a.ctypes.data for a in (V,X,perm,L,nu,off,ids,pos,ex,cw)],
                        len(off)-1,len(L),*t,mode,den,ms,out.ctypes.data)
                if not done:
                    print(name,t,"centralizer-witness" if mode else "coefficient",
                          "budget exhausted; NOT a zero",out.tolist(),flush=True)
                    break
                if mode:
                    print(name,t,"commuting lift found",bool(out[0]),flush=True)
                    if not out[0]:break
                else:
                    # For inverters, tr(c h^-1)=tr(c h), up to a sign
                    # when c^2=-I; the two products are conjugate by c.
                    assert out[0]%2==0
                    k=int(out[0]//2)
                    print("FULL COEFFICIENT",name,st,"alpha type",t,"k(h)",k,
                          "candidate tests",out[1],"basis leaves",out[2],flush=True)
                    if k:wanted.remove(t)
print("Co1 explicit collision already known for all involutions; types still without a positive full coefficient:",
      sorted(wanted),flush=True)
```

```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess
import time
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co2 on 2300 lines in the orthogonal complement of a Leech minimal vector.
start=time.monotonic()
rng=Random(42305421312000)
ORDER=42305421312000
I24=bytes(range(24))
def tab(g): return bytes.maketrans(I24,g)
def inv24(g):
    h=bytearray(24)
    for i,j in enumerate(g): h[j]=i
    return bytes(h)
def pts(w): return [i for i in I24 if w>>i&1]
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
code={0}
for i in range(12):
    b=(poly<<i)|(1<<23)
    code.update([w^b for w in code])
octs=sorted(w for w in code if w.bit_count()==8)
o=octs[0]
outside=pts(((1<<24)-1)^o)
planes={}
for b in octs:
    if (b&o).bit_count()==4: planes.setdefault(b&o,[]).append(b&~o)
def direction(i,j):
    w=(1<<i)|(1<<j)
    return tuple(k for k,B in planes.items() if any(t&w==w for t in B))
d=direction(*outside[:2])
u=list(I24)
for i in outside:
    u[i],=[j for j in outside if i!=j and direction(i,j)==d]
m24=[bytes([(i+1)%23 for i in range(23)]+[23]),
     bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]),bytes(u)]
rep={(0,1):I24}; todo=[(0,1)]; gs=[]; S=PermutationGroup([Permutation(list(I24))])
for p in todo:
    for g in m24:
        q=tuple(sorted(g[j] for j in p)); t=rep[p].translate(tab(g))
        if q not in rep:
            rep[q]=t; todo.append(q)
        else:
            h=t.translate(tab(inv24(rep[q]))); z=Permutation(list(h))
            if not S.contains(z):
                gs.append(h); S=PermutationGroup([Permutation(list(f)) for f in gs])
    if S.order()==887040: break
assert S.order()==887040

v=np.zeros(24,dtype=np.int16); v[:2]=[4,-4]
linekeys=set()
def save_roots(W):
    W=W[W@v==16]
    D=2*W-v
    if len(D):
        D*=np.sign(D[np.arange(len(D)),np.argmax(D!=0,axis=1)])[:,None]
        linekeys.update(z.tobytes() for z in D.astype(np.int8))
for i,j in combinations(range(24),2):
    W=np.zeros((4,24),dtype=np.int16)
    W[:,i]=[4,4,-4,-4]; W[:,j]=[4,-4,4,-4]
    save_roots(W)
signs=np.array([s for s in product((1,-1),repeat=8) if np.prod(s)==1],dtype=np.int16)
for w in octs:
    W=np.zeros((128,24),dtype=np.int16); W[:,pts(w)]=2*signs
    save_roots(W)
Z=1-2*np.array([[w>>j&1 for j in I24] for w in sorted(code)],dtype=np.int16)
for j in I24:
    W=Z.copy(); W[:,j]*=-3; save_roots(W)
assert len(linekeys)==2300
keys=sorted(linekeys); ix={k:i for i,k in enumerate(keys)}
V=np.frombuffer(b"".join(keys),np.int8).reshape(-1,24).astype(np.int16)
N=len(V); I=np.arange(N,dtype=np.uint16)
def pack(x): return np.ascontiguousarray(x,dtype=np.uint16)
def induced(W):
    W*=np.sign(W[np.arange(N),np.argmax(W!=0,axis=1)])[:,None]
    p=pack([ix[r.tobytes()] for r in W.astype(np.int8)])
    assert np.array_equal(np.sort(p),I)
    return p
gg=[]
for g in gs:
    W=np.empty_like(V); W[:,list(g)]=V if g[0]==0 else -V
    gg.append(induced(W))
span={0}
for w in sorted(code):
    if w&3 or w in span: continue
    gg.append(induced(V*(1-2*np.array([w>>j&1 for j in I24],dtype=np.int16))))
    span.update([x^w for x in span])
assert len(span)==1024
tets=[pts(15)]+[pts(w^15) for w in octs if w&15==15]
assert len(tets)==6 and sorted(sum(tets,[]))==list(I24)
W=V.copy()
for i,t in enumerate(tets):
    s=W[:,t].sum(axis=1)
    assert np.all(s%2==0)
    W[:,t]-=(s//2).astype(np.int16)[:,None]
    if i==1: W[:,t]*=-1
gg.append(induced(W))
gram=np.ascontiguousarray(np.abs(V@V.T),dtype=np.uint8)
assert all(np.array_equal(gram,gram[np.ix_(g,g)]) for g in gg)
print("Co2: 2300 lines; distinct absolute inner products",np.unique(gram),
      "generators",len(gg),flush=True)

# Random selection of generators, exact completion by the known Co2 order.
pool=gg[:]+[I.copy() for _ in range(8)]
def draw():
    for _ in range(12):
        i,j=rng.sample(range(len(pool)),2)
        b=pool[j] if rng.randrange(2) else np.argsort(pool[j])
        pool[i]=pool[i][b] if rng.randrange(2) else b[pool[i]]
    return pack(pool[rng.randrange(len(pool))])
base=[]; gens=[]; trs=[]; back=[]
def level(k):
    x=base[k]; D={x:I}; q=[x]
    for j in q:
        for h in gens[k]:
            y=int(h[j])
            if y not in D: D[y]=h[D[j]]; q.append(y)
    if k==len(trs): trs.append({}); back.append({})
    trs[k]=D; back[k]={y:pack(np.argsort(f)) for y,f in D.items()}
for trial in range(10000):
    a=draw()
    for k,x in enumerate(base):
        y=int(a[x])
        if y not in back[k]:
            gens[k].append(a); level(k); break
        a=back[k][y][a]
    else:
        moved=np.flatnonzero(a!=I)
        if len(moved):
            base.append(int(moved[0])); gens.append([a]); level(len(base)-1)
    size=1
    for D in trs: size*=len(D)
    if size==ORDER: break
assert size==ORDER,(size,base)
B=pack(base); O=np.array([0]+list(np.cumsum([len(D) for D in trs])),dtype=np.int32)
Tr=pack([t for D in trs for t in D.values()])
print("Co2 certified chain",base,[len(D) for D in trs],"product",size,flush=True)
del trs,back

src=r'''
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <vector>
using U=uint16_t; using L=int64_t;
const int n=2300;
static const U *B,*Tr,*a,*b,*ca,*cb;
static const int *O;
static const uint8_t *gr;
static int d,used,im[n],pre[n],dom[n],ds[n];
static U solution[n];
static int root(int i){while(i!=ds[i])i=ds[i]=ds[ds[i]];return i;}
static bool cycle(int x,int y){
    if(im[x]>=0)return im[x]==y;
    int u=x,v=y;
    do{
        if(pre[v]>=0 || ca[u]!=cb[v])return false;
        for(int j=0;j<used;j++){
            int t=dom[j];
            if(gr[u*n+t]!=gr[v*n+im[t]])return false;
        }
        im[u]=v;pre[v]=u;dom[used++]=u;
        u=a[u]; v=b[v];
    }while(u!=x);
    return v==y;
}
static void undo(int mark){while(used>mark){int j=dom[--used];pre[im[j]]=-1;im[j]=-1;}}
static bool dfs(int k,const U *f){
    if(k==d){
        for(int j=0;j<n;j++)if(f[a[j]]!=b[f[j]])return false;
        std::copy(f,f+n,solution);return true;
    }
    int x=B[k];U next[n];
    for(int q=O[k];q<O[k+1];q++){
        const U *t=Tr+q*n;int y=f[t[x]],mark=used;bool ok=false;
        if(cycle(x,y)){
            for(int j=0;j<n;j++)next[j]=f[t[j]];
            ok=dfs(k+1,next);
        }
        undo(mark);if(ok)return true;
    }
    return false;
}
extern "C" L run(int depth,const U* base,const int *off,const U* trans,const uint8_t* gram,
 const U* l,const U* r,const U* c,const U* e,int central){
    d=depth;B=base;O=off;Tr=trans;gr=gram;a=l;b=r;ca=c;cb=e;
    used=0;std::fill(im,im+n,-1);std::fill(pre,pre+n,-1);U id[n];
    for(int i=0;i<n;i++)id[i]=i;
    if(!central)return dfs(0,id);
    L ans=1;
    for(int k=0;k<d;k++){
        int x=B[k];for(int i=0;i<n;i++)ds[i]=i;
        for(int j=O[k];j<O[k+1];j++){
            const U *t=Tr+j*n;int y=t[x];
            if(root(x)==root(y))continue;
            int mark=used;
            if(cycle(x,y) && dfs(k+1,t)){
                for(int i=0;i<n;i++)ds[root(i)]=root(solution[i]);
            }
            undo(mark);
        }
        int count=0;for(int i=0;i<n;i++)count+=root(i)==root(x);
        ans*=count;
        if(!cycle(x,x))return -1;
    }
    return ans;
}
'''
tmp=TemporaryDirectory()
cpp=Path(tmp.name)/"co2.cpp"; so=Path(tmp.name)/"co2.so"
cpp.write_text(src)
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(cpp),"-o",str(so)],check=True)
lib=ct.CDLL(str(so)); fn=lib.run; fn.restype=ct.c_int64
fn.argtypes=[ct.c_int]+[ct.c_void_p]*8+[ct.c_int]
def run(a,b,c,e,central=0):
    return fn(len(B),*[z.ctypes.data for z in (B,O,Tr,gram,a,b,c,e)],central)
def powers(a):
    P=[I]; b=a
    while not np.array_equal(b,I): P.append(b); b=a[b]
    return P
def color(P):
    S=np.ascontiguousarray(np.stack([gram[I,g] for g in P[1:]],axis=1))
    R=S.view(np.dtype((np.void,S.shape[1]))).reshape(-1)
    un,cl,cnt=np.unique(R,return_inverse=True,return_counts=True)
    return (len(P),un.tobytes(),cnt.tobytes()),pack(cl.ravel())

records={}; rows=[]; covered=1; resolved=0
for trial in range(1500):
    a=draw(); P=powers(a)
    for j,h in enumerate(P[1:],1):
        Q=[P[(i*j)%len(P)] for i in range(len(P)//np.gcd(len(P),j))]
        sig,c=color(Q); vs=records.setdefault(sig,[])
        if any(run(v,h,e,c) for v,e in vs): continue
        cen=run(h,h,c,c,1)
        assert cen>0 and ORDER%cen==0
        sz=ORDER//cen; covered+=sz
        assert covered<=ORDER
        vs.append((h,c))
        w=None
        for r in range(2,len(Q)):
            if np.gcd(r,len(Q))!=1: continue
            R=[Q[(r*i)%len(Q)] for i in range(len(Q))]
            s,f=color(R)
            if s==sig and run(h,Q[r],c,f):
                w=(1,r);break
        if w is None:
            for s in range(2,len(Q)):
                m=len(Q)//np.gcd(s,len(Q))
                S=[Q[(i*s)%len(Q)] for i in range(m)]
                sigs,cs=color(S)
                for r in range(s+1,len(Q)):
                    if len(Q)//np.gcd(r,len(Q))!=m:continue
                    sigt,cr=color([Q[(i*r)%len(Q)] for i in range(m)])
                    if sigt==sigs and run(Q[s],Q[r],cs,cr):
                        w=(s,r);break
                if w:break
        resolved+=int(w is not None)
        rows.append((len(Q),sz,int(np.count_nonzero(h==I)),w))
        print("Co2",rows[-1],"coverage",covered,"of",ORDER,
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if covered==ORDER or time.monotonic()-start>252:break
print("Co2 (order,class size,fixed lines,conjugate exponents); local classes with ties may be permuted:",
      sorted(rows,key=lambda x:(x[:3],str(x[3]))))
print("Co2 distinct nonidentity classes",len(rows),"fusion exclusions",resolved,
      "uncovered elements",ORDER-covered,"coefficient stage still needed for",
      [r[:3] for r in rows if r[3] is None],flush=True)
tmp.cleanup()
```

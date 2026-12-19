```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co2 involutions: an odd-index monomial subgroup contains a Sylow 2-subgroup.
# Fuse its involutions explicitly, then count inverting involutions of suitable
# powers. This does not require enumerating a large involution centralizer.
ORDER=42305421312000
rng=Random(42305421312000)
E=bytes(range(24))
def tab(p): return bytes.maketrans(E,p)
def inv(p):
    z=bytearray(24)
    for i,j in enumerate(p): z[j]=i
    return bytes(z)
def pts(m): return [i for i in E if m>>i&1]
def image(m,g): return sum(1<<g[i] for i in pts(m))
def pg(gs): return PermutationGroup([Permutation(list(g)) for g in gs])
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
code={0}
for i in range(12):
    b=(poly<<i)|(1<<23)
    code.update([w^b for w in code])
octs=sorted(w for w in code if w.bit_count()==8)
o=octs[0]; out=pts(((1<<24)-1)^o); planes={}
for w in octs:
    if (w&o).bit_count()==4: planes.setdefault(w&o,[]).append(w&~o)
def direction(i,j):
    m=(1<<i)|(1<<j)
    return tuple(k for k,B in planes.items() if any(t&m==m for t in B))
d=direction(*out[:2]); u=list(E)
for i in out: u[i],=[j for j in out if i!=j and direction(i,j)==d]
m24=[bytes([(i+1)%23 for i in range(23)]+[23]),
     bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]),bytes(u)]
rep={(0,1):E}; todo=[(0,1)]; gs=[]; G=pg([E])
for p in todo:
    for g in m24:
        q=tuple(sorted(g[j] for j in p)); t=rep[p].translate(tab(g))
        if q not in rep: rep[q]=t; todo.append(q)
        else:
            h=t.translate(tab(inv(rep[q])))
            if not G.contains(Permutation(list(h))): gs.append(h); G=pg(gs)
    if G.order()==887040: break
assert G.order()==887040

v=np.zeros(24,dtype=np.int16); v[:2]=[4,-4]
keys=set()
def save(W):
    D=2*W[W@v==16]-v
    if len(D):
        D*=np.sign(D[np.arange(len(D)),np.argmax(D!=0,axis=1)])[:,None]
        keys.update(z.tobytes() for z in D.astype(np.int8))
for i,j in combinations(range(24),2):
    W=np.zeros((4,24),dtype=np.int16); W[:,i]=[4,4,-4,-4]; W[:,j]=[4,-4,4,-4]; save(W)
signs=np.array([s for s in product((1,-1),repeat=8) if np.prod(s)==1],dtype=np.int16)
for w in octs:
    W=np.zeros((128,24),dtype=np.int16); W[:,pts(w)]=2*signs; save(W)
Z=1-2*np.array([[w>>j&1 for j in E] for w in sorted(code)],dtype=np.int16)
for j in E:
    W=Z.copy(); W[:,j]*=-3; save(W)
keys=sorted(keys); ix={k:i for i,k in enumerate(keys)}
V=np.frombuffer(b"".join(keys),np.int8).reshape(-1,24).astype(np.int16)
N=len(V); assert N==2300
def pack(x): return np.ascontiguousarray(x,dtype=np.uint16)
I=pack(range(N))
def induced(W):
    W*=np.sign(W[np.arange(N),np.argmax(W!=0,axis=1)])[:,None]
    p=pack([ix[r.tobytes()] for r in W.astype(np.int8)])
    assert np.array_equal(np.sort(p),I)
    return p
def monomial(g,w):
    W=np.empty_like(V); W[:,list(g)]=V
    W[:,pts(w)]*=-1
    return induced(W)
sg=[]; span={0}
for w in sorted(code):
    if w&3 or w in span: continue
    sg.append(w); span.update([x^w for x in span])
assert len(span)==1024 and ORDER%(887040*1024)==0 and ORDER//(887040*1024)%2==1
gg=[monomial(g,0) for g in gs]+[monomial(E,w) for w in sg]
tets=[pts(15)]+[pts(w^15) for w in octs if w&15==15]
W=V.copy()
for i,t in enumerate(tets):
    s=W[:,t].sum(axis=1); assert np.all(s%2==0)
    W[:,t]-=(s//2).astype(np.int16)[:,None]
    if i==1: W[:,t]*=-1
gg.append(induced(W))
gram=np.ascontiguousarray(np.abs(V@V.T),dtype=np.uint8)
assert all(np.array_equal(gram,gram[np.ix_(g,g)]) for g in gg)
pool=gg[:]+[I.copy() for _ in range(8)]
def walk():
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
for trial in range(15000):
    a=walk()
    for k,x in enumerate(base):
        y=int(a[x])
        if y not in back[k]: gens[k].append(a); level(k); break
        a=back[k][y][a]
    else:
        moved=np.flatnonzero(a!=I)
        if len(moved): base.append(int(moved[0])); gens.append([a]); level(len(base)-1)
    size=1
    for D in trs: size*=len(D)
    if size==ORDER: break
assert size==ORDER
B=pack(base); O=np.array([0]+list(np.cumsum([len(D) for D in trs])),dtype=np.int32)
Tr=pack([t for D in trs for t in D.values()])
del back,trs
def uniform():
    g=I
    for lo,hi in zip(O,O[1:]): g=g[Tr[rng.randrange(int(lo),int(hi))]]
    return g
def powers(a):
    P=[I]; b=a
    while not np.array_equal(b,I): P.append(b); b=a[b]
    return P
def fix(a): return int(np.count_nonzero(a==I))

# Work in the quotient M22:2 on 24 coordinates first.
Gset={E}; q=[E]; gt=[tab(g) for g in gs]
for a in q:
    for t in gt:
        b=a.translate(t)
        if b not in Gset: Gset.add(b); q.append(b)
assert len(q)==887040
left={p for p in q if p.translate(tab(p))==E}
pclasses=[]
while left:
    p=min(left); orb=[p]; left.remove(p)
    for a in orb:
        at=tab(a)
        for g,t in zip(gs,gt):
            b=inv(g).translate(at).translate(t)
            if b in left: left.remove(b); orb.append(b)
    want=887040//len(orb)
    if p==E: cg=gs
    else:
        cg=[]; H=pg([E]); pt=tab(p)
        for a in q:
            if a.translate(pt)==p.translate(tab(a)) and not H.contains(Permutation(list(a))):
                cg.append(a); H=pg(cg)
                if H.order()==want: break
        assert H.order()==want
    pclasses.append((p,cg,len(orb)))
del q,Gset
print("Monomial subgroup index",ORDER//(887040*1024),
      "coordinate involution class sizes (identity included)",[n for p,c,n in pclasses],flush=True)

fused={}; local=[]
for p,cg,psz in pclasses:
    left={x for x in span if image(x,p)==x}
    shifts=[x^image(x,p) for x in sg]
    maps=[{w:image(w,g) for w in left} for g in cg]
    while left:
        w=min(left); left.remove(w); orb=[w]
        for x in orb:
            for y in [x^s for s in shifts]+[D[x] for D in maps]:
                if y in left: left.remove(y); orb.append(y)
        if p==E and w==0: continue
        a=monomial(p,w); assert np.array_equal(a[a],I) and fix(a)<N
        f=fix(a)
        if f not in fused: fused[f]=a; tries=0
        else:
            z=fused[f]
            for tries in range(1,3001):
                g=uniform(); y=g[z[np.argsort(g)]]
                P=powers(y[a])
                if len(P)%2:
                    t=P[len(P)//2]
                    assert np.array_equal(t[y[np.argsort(t)]],a)
                    break
            else: raise AssertionError(("unproved fusion at fixed count",f))
        local.append((psz,len(orb),f))
        print("Co2 monomial involution",psz,len(orb),"fixed",f,
              "odd-product fusion trials",tries,flush=True)
print("COMPLETE Co2 involution classification, by number of fixed lines",sorted(fused),
      "monomial classes",dict(Counter(f for _,_,f in local)),flush=True)

# For involutions C, c*h lies in C iff c inverts h and c*h is in the
# required involution class. Enumerate such c in the unique-factor chain.
src=r'''
#include <cstdint>
#include <algorithm>
using U=uint16_t; using L=int64_t;
const int n=2300;
static const U *B,*Tr,*h,*hi;
static const int *O;
static const uint8_t *gr;
static int d,used,im[n],pre[n],dom[n],flen,cl[n];
static L work,budget,ans;
static bool link(int x,int y){
    if(im[x]>=0)return im[x]==y;
    if(pre[y]>=0 || cl[x]!=cl[y])return false;
    for(int j=0;j<used;j++){int t=dom[j];if(gr[x*n+t]!=gr[y*n+im[t]])return false;}
    im[x]=y;pre[y]=x;dom[used++]=x;return true;
}
static bool cycle(int x,int y){
    if(im[x]>=0)return im[x]==y;
    int u=x,v=y;
    do{
        if(!link(u,v)||!link(v,u))return false;
        u=h[u];v=hi[v];
    }while(u!=x);
    return v==y;
}
static void undo(int mark){while(used>mark){int j=dom[--used];pre[im[j]]=-1;im[j]=-1;}}
static void dfs(int k,const U *g){
    if(k==d){
        int u=0,v=0;
        for(int i=0;i<n;i++){
            if(g[g[i]]!=i || g[h[i]]!=hi[g[i]])return;
            u+=g[i]==i;v+=g[h[i]]==i;
        }
        ans+=u==flen && v==flen;return;
    }
    int x=B[k];U next[n];
    for(int j=O[k];j<O[k+1];j++){
        if(++work>budget)return;
        const U* t=Tr+j*n;int mark=used;
        if(cycle(x,g[t[x]])){
            for(int i=0;i<n;i++)next[i]=g[t[i]];
            dfs(k+1,next);
        }
        undo(mark);
    }
}
extern "C" L count(int depth,const U* base,const int *off,const U* ts,const uint8_t* gram,
                    const U* a,const U* b,int f,L lim,L* steps){
    d=depth;B=base;O=off;Tr=ts;gr=gram;h=a;hi=b;flen=f;budget=lim;
    used=0;ans=0;work=0;std::fill(im,im+n,-1);std::fill(pre,pre+n,-1);U id[n];
    for(int i=0;i<n;i++){
        id[i]=i;int t=h[i],l=1;while(t!=i){++l;t=h[t];}cl[i]=l;
    }
    dfs(0,id);*steps=work;return work>budget?-1:ans;
}
'''
roots={f:[] for f in fused}
for trial in range(300):
    b=uniform(); P=powers(b); n=len(P)
    if n%2==0 and n>=6:
        f=fix(P[n//2])
        assert f in fused
        if all(n!=m for m,_,_ in roots[f]): roots[f].append((n,trial,P))
with TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"count.cpp"; so=Path(tmp)/"count.so"
    cpp.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(cpp),"-o",str(so)],check=True)
    lib=ct.CDLL(str(so)); fn=lib.count; fn.restype=ct.c_int64
    fn.argtypes=[ct.c_int]+[ct.c_void_p]*6+[ct.c_int,ct.c_int64,ct.POINTER(ct.c_int64)]
    def k(h,f,budget):
        hi=pack(np.argsort(h)); steps=ct.c_int64()
        res=fn(len(B),*[z.ctypes.data for z in (B,O,Tr,gram,h,hi)],f,budget,ct.byref(steps))
        return res,steps.value
    for f,a in sorted(fused.items()):
        v,steps=k(a,f,10000000)
        if v>0:
            print("CERT Co2 involution fixed",f,"h=alpha k",v,"search steps",steps,flush=True)
            continue
        print("Co2 fixed",f,"k(alpha)",v if v>=0 else "budget exhausted",flush=True)
        hit=False
        for n,trial,P in sorted(roots[f],key=lambda r:-r[0]):
            for r in (1,2):
                v,steps=k(P[r],f,12000000)
                if v<=0: continue
                print("CERT Co2 fixed",f,"root b order",n,"uniform draw index",trial,
                      "alpha=b^",n//2,"h=b^",r,"h order",len(powers(P[r])),
                      "h fixed lines",fix(P[r]),"k",v,"search steps",steps,flush=True)
                hit=True
                break
            if hit: break
        if not hit: print("COEFFICIENT UNRESOLVED: Co2 involution fixed",f,flush=True)
```

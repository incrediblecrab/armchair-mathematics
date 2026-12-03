```python
import tempfile, pathlib, subprocess, sys
w = pathlib.Path(tempfile.mkdtemp(prefix="wilson16-"))
print("workspace", w, flush=True)
(w/"recon.cpp").write_text(r'''
#include <cstdint>
#include <vector>
#include <algorithm>
#include <limits>
using U = unsigned __int128;
using I = int64_t;
extern "C" void term(U* out, const I* src, int ns, int sa, int sb,
                     int A, int B, const int* offsets, const int* ids,
                     int nf, const int* factors, int sign) {
    std::vector<U> v(A*B);
    for(int k=0;k<ns;k++){
        if(offsets[k]==offsets[k+1]) continue;
        std::fill(v.begin(),v.end(),0);
        const I* f=src+(size_t)k*sa*sb;
        for(int b=0;b<std::min(sb,B);b++)
            for(int a=0;a<std::min(sa,A);a++) v[b*A+a]=(U)f[b*sa+a];
        for(int j=0;j<nf;j++){
            int a=factors[3*j], b=factors[3*j+1], e=factors[3*j+2], delta=b*A+a;
            if(a>=A||b>=B) continue;
            for(int l=0;l<e;l++)
                for(int y=B-1;y>=b;y--)
                    for(int i=y*A+A-1, end=y*A+a;i>=end;i--) v[i]-=v[i-delta];
            for(int l=0;l< -e;l++)
                for(int y=b;y<B;y++)
                    for(int i=y*A+a, end=y*A+A;i<end;i++) v[i]+=v[i-delta];
        }
        for(int j=offsets[k];j<offsets[k+1];j++){
            U* o=out+(size_t)ids[j]*A*B;
            if(sign==1) for(int i=0;i<A*B;i++) o[i]+=v[i];
            else for(int i=0;i<A*B;i++) o[i]-=v[i];
        }
    }
}
extern "C" int store(const U* x,I* y,int n){
    U M=std::numeric_limits<I>::max();
    for(int i=0;i<n;i++){
        if(x[i]>M && -x[i]>M) return 1;
        y[i]=x[i]<=M?(I)x[i]:-(I)(-x[i]);
    }
    return 0;
}
''')
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(w/"recon.cpp"),"-o",str(w/"recon.so")],check=True)
(w/"sweep.py").write_text(r'''
from collections import Counter
from functools import cache,lru_cache
from itertools import groupby,accumulate
from pathlib import Path
from math import comb
import ctypes as ct, numpy as np,sys,time
W=Path(__file__).resolve().parent
@cache
def parts(n,cap=16):
    return ((),) if not n else tuple((i,)+u for i in range(min(n,cap),0,-1) for u in parts(n-i,i))
@cache
def strips(v,r):
    groups=[(a,len(list(g))) for a,g in groupby(v)]
    def walk(i,k,p):
        if i==len(groups):
            yield p+(1,)*k
            return
        a,c=groups[i]
        for j in range(min(c,k)+1):
            yield from walk(i+1,k-j,p+(a+1,)*j+(a,)*(c-j))
    return tuple(walk(0,r,()))
@cache
def targets(u):
    U=tuple(accumulate(u+(0,)*16))
    return tuple(l for l in parts(sum(u)) if all(x<=y for x,y in zip(accumulate(l),U)))
@cache
def db(u):
    return sum(comb(a,2) for a in u),sum(i*a for i,a in enumerate(u,1))
@cache
def choose(u):
    cand=[]
    for r in range(1,len(u)+1):
        if r<len(u) and u[r-1]==u[r]: continue
        v=tuple(a-(i<r) for i,a in enumerate(u) if a-(i<r))
        zz=tuple(z for z in strips(v,r) if z!=u)
        cand.append((sum(len(targets(z)) for z in zz),r,v,zz))
    return min(cand)[1:]
src=tuple(u for u in parts(16) if u[0]>2 and len(u)>1 and u[1]>1)
needed=set(src)
for n in range(16,0,-1):
    for u in parts(n):
        if u in needed:
            _,v,zz=choose(u)
            needed.update((v,*zz))
@cache
def legs(u,i,j):
    return sum(x>j for x in u[i+1:])
@cache
def cfac(u):
    return Counter((a-j-1,legs(u,i,j)+1) for i,a in enumerate(u) for j in range(a))
def correction(v,z):
    # Macdonald's vertical Pieri factor: product b_z(s)/b_v(s) over C minus R.
    changed={i for i in range(len(z)) if i>=len(v) or v[i]!=z[i]}
    cols={z[i]-1 for i in changed}
    h=Counter()
    for i,a in enumerate(v):
        if i in changed: continue
        for j in cols:
            if j>=a: continue
            arm=a-j-1
            for y,e in ((z,1),(v,-1)):
                L=legs(y,i,j)
                h[arm,L+1]+=e
                h[arm+1,L]-=e
    return h
def name(u): return W/("J_"+"_".join(map(str,u))+".npz")
@lru_cache(maxsize=12)
def load(u):
    with np.load(name(u)) as f: return f["c"]
lib=ct.CDLL(str(W/"recon.so"))
p=ct.c_void_p
ii=ct.c_int
lib.term.argtypes=[p,p,ii,ii,ii,ii,ii,p,p,ii,p,ii]
lib.term.restype=None
lib.store.argtypes=[p,p,ii]
lib.store.restype=ii
def ip(xs): return np.asarray(xs,dtype=np.int32,order="C")
def reconstruct(u):
    if not u:
        c=np.ones((1,1,1),dtype=np.int64)
    else:
        r,v,zz=choose(u)
        D,K=db(u); A,B=D+1,K+1
        ts=targets(u); lookup={l:i for i,l in enumerate(ts)}
        out=np.zeros((len(ts),B,A,2),np.uint64)
        for ix,y in enumerate((v,)+zz):
            f=load(y)
            fac=cfac(u).copy()
            fac.subtract(cfac(y))
            if ix: fac.update(correction(v,y))
            triples=ip([(a,b,k) for (a,b),k in fac.items() if k])
            ids=[]; of=[0]
            for l in targets(y):
                if ix: ids.append(lookup[l])
                else: ids.extend(lookup[z] for z in strips(l,r))
                of.append(len(ids))
            of,ids=ip(of),ip(ids)
            lib.term(out.ctypes.data,f.ctypes.data,len(f),f.shape[2],f.shape[1],A,B,
                     of.ctypes.data,ids.ctypes.data,len(triples),triples.ctypes.data,1 if not ix else -1)
        c=np.empty(out.shape[:-1],dtype=np.int64)
        assert not lib.store(out.ctypes.data,c.ctypes.data,c.size),("needs wider storage",u)
        assert np.array_equal(c,(-1)**sum(u)*c[:,::-1,::-1]),("inversion",u)
        diag=np.zeros((B,A),np.int64); diag[0,0]=1
        for (a,b),e in cfac(u).items():
            for _ in range(e): diag[b:,a:]-=diag[:B-b,:A-a].copy()
        assert np.array_equal(c[lookup[u]],diag),("diagonal",u)
    np.savez_compressed(name(u),c=c)
if __name__=="__main__":
    start=time.monotonic(); budget=int(sys.argv[1])
    for n in range(17):
        todo=[u for u in reversed(parts(n)) if u in needed and not name(u).exists()]
        for u in todo:
            reconstruct(u)
            if time.monotonic()-start>budget:
                print("checkpoint after",u,flush=True); sys.exit()
        if todo: print("finished size",n,"new",len(todo),"elapsed",round(time.monotonic()-start,1),flush=True)
    print("generic reconstruction complete:",len(src),"sources",sum(map(lambda u:len(targets(u)),src)),"pairs")
''')
subprocess.run([sys.executable,str(w/"sweep.py"),"245"],check=True)
```

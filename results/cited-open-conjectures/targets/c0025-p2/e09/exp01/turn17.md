```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import random
import shutil
import subprocess
import numpy as np

def co3_involutions():
    G = 495766656000
    rng = random.Random(170775)
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    def bits(t): return [i for i in range(24) if t>>i&1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>23)
    inside,outside = bits(O),bits(((1<<24)-1)^O)
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a]=b
        by={sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        return np.array(p)
    seven = [i for i in inside if i!=23]
    coords=[np.array([(j+1)%23 for j in range(23)]+[23]),lift(seven[:3]),lift(seven)]
    w=np.ones(24,dtype=np.int64)
    w[23]=5
    X=np.zeros((276,24),dtype=np.int64)
    for i in range(23):X[i,i]=X[i,23]=4
    for j,o in enumerate(a for a in octads if a>>23):X[23+j,bits(o)]=2
    ix={v.tobytes():i for i,x in enumerate(X) for v in (x,w-x)}
    def perm(Y):return np.array([ix[v.tobytes()] for v in Y],dtype=np.uint16)
    gs=[perm(X[:,np.argsort(p)]) for p in coords]
    Id=np.eye(24,dtype=np.int64)
    ms=[Id[:,np.argsort(p)] for p in coords]
    def sext(Y,T):
        t=mask(T)
        blocks=[bits(t)]+[bits(a^t) for a in octads if a&t==t]
        Z=Y.copy()
        for i,b in enumerate(blocks):
            s=Y[:,b].sum(axis=1,keepdims=True)
            assert np.all(s%2==0)
            Z[:,b]=(1 if i==0 else -1)*(Y[:,b]-s//2)
        return Z
    r=seven[0]
    p=lift([r,23,seven[1]])
    for triple in combinations([i for i in range(23) if i!=r],3):
        Y=sext(sext(np.vstack([w,X,4*Id]),[23,*triple]),[r,*triple])[:,np.argsort(p)]
        assert np.array_equal(Y[0],w)
        extra=perm(Y[1:277])
        if max(extra[:23])>=23:break
    else:raise ArithmeticError("no nonmonomial generator")
    prime=101
    gs.append(extra)
    ms.append(Y[277:]*pow(4,-1,prime)%prime)
    E=np.arange(276,dtype=np.uint16)
    def cycles(p):
        seen=set()
        c=np.empty(276,dtype=np.uint16)
        for i in range(276):
            if i in seen:continue
            u=[]
            while i not in seen:
                u.append(i);seen.add(i);i=int(p[i])
            c[u]=len(u)
        return c
    def spectral(p,m):
        lens=cycles(p)
        d=lcm(*map(int,np.unique(lens)))
        ds=[j for j in range(1,d+1) if d%j==0]
        u=Id
        traces=[]
        for j in range(1,d+1):
            u=u@m%prime
            if j in ds:
                a=(int(u.trace())+50)%prime-50
                assert -24<=a<=24
                traces.append(a-1)
        assert np.array_equal(u,Id)
        fixes=[int(np.count_nonzero(j%lens==0)) for j in ds]
        return d,tuple(traces),tuple(fixes),lens

    src=r'''
#include <stdint.h>
#include <stddef.h>
#include <vector>
#include <unordered_set>
#include <algorithm>
typedef uint16_t U;
struct Data{int k; const int *off,*fo,*po; const U *tr,*xs,*vs,*p,*q,*lp,*lq;};
static int go(const Data *a,int i,const U *t,int count){
    if(i==a->k)return 1;
    U u[276]; int ans=0;
    for(int j=a->off[i];j<a->off[i+1];j++){
        const U *s=a->tr+276*(size_t)j;
        for(int k=a->fo[i];k<a->fo[i+1];k++){
            int b=a->xs[k];if(a->lp[b]!=a->lq[t[s[b]]])goto bad;
        }
        for(int k=a->po[i];k<a->po[i+1];k++){
            int b=a->vs[k];if(t[s[a->p[b]]]!=a->q[t[s[b]]])goto bad;
        }
        for(int b=0;b<276;b++)u[b]=t[s[b]];
        if(go(a,i+1,u,0)){if(!count)return 1;ans++;}
        bad:;
    }
    return ans;
}
extern "C" uint64_t solve(int k,const int *off,const int *fo,const int *po,const U *tr,
    const U *xs,const U *vs,const U *p,const U *q,const U *lp,const U *lq,int cent){
    Data a={k,off,fo,po,tr,xs,vs,p,q,lp,lq};
    U e[276];for(int i=0;i<276;i++)e[i]=i;
    if(!cent)return go(&a,0,e,0);
    uint64_t z=1;for(int i=0;i<k;i++)z*=go(&a,i,e,1);return z;
}
extern "C" int sets(const U *gs,int ng,const U *reps,int nr,const U *seed,int k,int n,
    const uint64_t *z,int *fix){
    std::unordered_set<uint64_t> seen;seen.reserve(n);
    std::vector<U> queue;queue.reserve((size_t)n*k);
    std::vector<uint64_t> hashes;hashes.reserve(n);
    uint64_t hash=0;for(int j=0;j<k;j++){hash+=z[seed[j]];queue.push_back(seed[j]);}
    seen.insert(hash);hashes.push_back(hash);
    U v[276];
    for(size_t i=0;i<hashes.size();i++)for(int t=0;t<ng;t++){
        const U *g=gs+276*t;hash=0;
        for(int j=0;j<k;j++){v[j]=g[queue[i*k+j]];hash+=z[v[j]];}
        if(seen.insert(hash).second){
            if(hashes.size()==(size_t)n)return -1;
            hashes.push_back(hash);queue.insert(queue.end(),v,v+k);
        }
    }
    if(hashes.size()!=(size_t)n)return hashes.size();
    for(int t=0;t<nr;t++){
        uint64_t zz[276];for(int j=0;j<276;j++)zz[j]=z[reps[276*t+j]];
        int ans=0;
        for(int i=0;i<n;i++){
            hash=0;for(int j=0;j<k;j++)hash+=zz[queue[(size_t)i*k+j]];
            ans+=hash==hashes[i];
        }
        fix[t]=ans;
    }
    return n;
}'''
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/"co3.so")
        subprocess.run([shutil.which("c++"),"-x","c++","-std=c++17","-O3","-shared","-fPIC",
                        "-o",so,"-"],input=src,text=True,check=True)
        lib=ctypes.CDLL(so)
        solve=lib.solve
        solve.argtypes=[ctypes.c_int]+[ctypes.c_void_p]*10+[ctypes.c_int]
        solve.restype=ctypes.c_uint64
        def matcher(p,lp):
            prev=np.argsort(p)
            p=p.copy()
            for attempt in range(8):
                size,gens=G,gs
                ts,fs=[],[np.zeros(276,dtype=bool)]
                while size>1 and gens:
                    F=np.all(np.array(gens)==E,axis=0)
                    mv=np.flatnonzero(~F)
                    force=mv[F[p[mv]]|F[prev[mv]]]
                    opts=force if len(force) else mv
                    b=int(opts[np.argmax(lp[opts])])
                    pts,tr=[b],{b:E}
                    for y in pts:
                        for g in gens:
                            z=int(g[y])
                            if z not in tr:
                                pts.append(z);tr[z]=g[tr[y]]
                    assert size%len(pts)==0
                    size//=len(pts)
                    ts.append(np.array(list(tr.values())))
                    if size==1:
                        fs.append(np.ones(276,dtype=bool));break
                    inv={y:np.argsort(t).astype(np.uint16) for y,t in tr.items()}
                    ng=[]
                    for _ in range(350):
                        y,g=rng.choice(pts),rng.choice(gens)
                        a=inv[int(g[y])][g[tr[y]]]
                        if np.any(a!=E):ng.append(a)
                        if len(ng)==26:break
                    gens=ng
                    if gens:fs.append(np.all(np.array(gens)==E,axis=0))
                if size==1:break
            else:raise ArithmeticError("transporter chain incomplete")
            assert prod(map(len,ts))==G
            def offs(a):return np.array([0,*np.cumsum(list(map(len,a)))],dtype=np.int32)
            xs=[np.flatnonzero(y&~x) for x,y in zip(fs,fs[1:])]
            vs=[np.flatnonzero((y&y[p])&~(x&x[p])) for x,y in zip(fs,fs[1:])]
            assert sum(map(len,xs))==sum(map(len,vs))==276
            args=[offs(ts),offs(xs),offs(vs),np.concatenate(ts),
                  np.concatenate(xs).astype(np.uint16),np.concatenate(vs).astype(np.uint16),p]
            def match(q,lq,central=False):
                return solve(len(ts),*[x.ctypes.data for x in args+[q,lp,lq]],int(central))
            return match
        def ipow(p,d):
            a=E
            while d:
                if d&1:a=p[a]
                d//=2
                if d:p=p[p]
            return a
        rows=[(1,G,G,(23,),(276,),E)]
        known={}
        total=1
        p,m=E,Id
        for it in range(6000):
            for _ in range(rng.randint(3,14)):
                j=rng.randrange(len(gs))
                p,m=gs[j][p],m@ms[j]%prime
            o=lcm(*map(int,np.unique(cycles(p))))
            a,u=E,Id
            for j in range(1,o):
                a,u=p[a],u@m%prime
                if o%j:continue
                d,tr,fp,lens=spectral(a,u)
                h=(d,tr,fp)
                if h in known and it<90:continue
                units=[v for v in range(1,d) if gcd(v,d)==1]
                ps=[ipow(a,v) for v in units]
                if any(any(fn(b,lens) for b in ps) for fn in known.get(h,[])):continue
                fn=matcher(a,lens)
                cent=fn(a,lens,True)
                norm=cent*sum(fn(b,lens) for b in ps)
                assert norm and G%norm==0 and norm%cent==0
                known.setdefault(h,[]).append(fn)
                rows.append((d,norm,cent,tr,fp,a.copy()))
                total+=G//norm*len(units)
                assert total<=G
                if total==G:break
            if total==G:break
        assert total==G
        rows.sort(key=lambda t:(t[0],t[1],t[3],t[4]))
        sizes=[G//v[1]*sum(gcd(i,v[0])==1 for i in range(1,v[0]+1)) for v in rows]
        print("Co3 rational classes",len(rows),"ordinary classes",sum(c//(G//v[2]) for c,v in zip(sizes,rows)),
              "degree-23 and degree-276 spectra distinguish",len(known)+1,flush=True)
        R=np.array([v[-1] for v in rows],dtype=np.uint16)
        gg=np.array(gs)
        salts=np.array([rng.getrandbits(64) for _ in E],dtype=np.uint64)
        fn=lib.sets
        fn.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,
                     ctypes.c_int,ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p]
        fn.restype=ctypes.c_int
        characters=[]
        for idx,v in enumerate(rows):
            if v[0]!=2:continue
            n=sizes[idx]
            seed=np.flatnonzero(v[-1]==E).astype(np.uint16)
            assert len(seed)>0
            pi=np.zeros(len(rows),dtype=np.int32)
            z=fn(gg.ctypes.data,len(gg),R.ctypes.data,len(R),seed.ctypes.data,len(seed),n,
                 salts.ctypes.data,pi.ctypes.data)
            # Fix(t) is a G-equivariant image of the involution class. An
            # orbit of full size proves injectivity both of Fix and of hash.
            print("Co3 involution fixed-set orbit",z,"of",n,"block size",len(seed),flush=True)
            if z!=n:continue
            vals=pi.tolist()
            assert vals[0]==n and sum(s*y for s,y in zip(sizes,vals))==G
            D=sum(s for s,y in zip(sizes,vals) if not y)
            rank=Fraction(sum(s*y*y for s,y in zip(sizes,vals)),G)
            assert rank.denominator==1
            print("Co3/C(t) centralizer",v[2],"degree",n,"rank",rank,"D",D,
                  "delta",Fraction(D,G),"gap",325*D-89*G,flush=True)
            characters.append(vals)
        print("Co3 class data: (order,cyclic normalizer,element centralizer,traces of 23 on divisor powers,"
              "fixed points of 276 on divisor powers, involution-action values)",flush=True)
        for i,(d,n,c,tr,fp,_) in enumerate(rows):
            print((d,n,c,list(tr),list(fp),[x[i] for x in characters]))
co3_involutions()
```

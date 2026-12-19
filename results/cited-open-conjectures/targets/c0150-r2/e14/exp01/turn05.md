```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from hashlib import sha256
from base64 import b85encode
from zlib import compress
import sys

# Keep the generator portable across workspace resets. Its compressed source
# is printed, not a path to a file that a later run would have to find.
src = r'''
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import disk_usage, which
from time import monotonic
from hashlib import sha256
import ctypes as ct
import subprocess
import numpy as np

P = 998244353
u = np.uint64
W = [[0]+[pow((1-pow(q,j,P))%P,-1,P) for j in range(1,33)] for q in (3,9)]
den = tuple(prod(1-pow(q,j,P) for j in range(1,33))%P for q in (3,9))
assert den == (351839196,497497185)

def parts(n,k=1):
    if not n:
        yield ()
    for i in range(k,min(15,n)+1):
        for t in parts(n-i,i):
            yield (i,)+t

forest = [1]+[0]*31
R = [0]
for k in range(1,17):
    R.append(forest[k-1])
    if k<16:
        forest = [sum(comb(R[k]+j-1,j)*forest[i-k*j] for j in range(i//k+1))
                  for i in range(32)]
code = [None,np.array([2],dtype=u)]
last = [None,np.zeros(1,dtype=np.int8)]
idx = [None,np.zeros(1,dtype=np.int32)]
# 32*leaves + pendant two-vertex branches, in the parent-attached limb.
sig = [None,np.array([32],dtype=np.int16)]
F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]

def roots():
    for n in range(2,17):
        code.append(np.empty(R[n],dtype=u))
        last.append(np.empty(R[n],dtype=np.int8))
        idx.append(np.empty(R[n],dtype=np.int32))
        sig.append(np.empty(R[n],dtype=np.int16))
        for f in F:
            f.append(np.empty((R[n],n),dtype=np.uint32))
        pos = 0
        for k in range(1,n):
            t = n-k
            e = np.flatnonzero(last[t]<=k)
            lo = np.where(last[t][e]==k,idx[t][e],0)
            mult = R[k]-lo.astype(np.int64)
            m = int(mult.sum())
            if not m:
                continue
            tt = np.repeat(e,mult)
            cc = np.arange(m)-np.repeat(np.cumsum(mult)-mult-lo,mult)
            for off in range(0,m,4096):
                i,j = tt[off:off+4096],cc[off:off+4096]
                sl = slice(pos,pos+len(i))
                code[n][sl] = (((code[t][i]>>1)<<(2*k))|code[k][j])<<1
                last[n][sl],idx[n][sl] = k,j
                sig[n][sl] = sig[t][i]+sig[k][j]-32*(t==1)-(t==2)+(n==2)
                for f,s in zip(F,S):
                    x = f[t][i].astype(u)
                    h = np.column_stack((s[k][j],P-f[k][j])).astype(u)
                    y = np.zeros((len(i),n),dtype=u)
                    for d in range(t):
                        y[:,d:d+k+1] += x[:,d,None]*h
                    f[n][sl] = y%P
                pos += len(i)
        assert pos == R[n] == np.unique(code[n]).size
        for f,s,w in zip(F,S,W):
            s.append((f[n].astype(u)@np.array(w[1:n+1],dtype=u)%P).astype(np.uint32))
roots()

def census():
    freq = [None]+[dict(zip(map(int,z),map(int,v))) for z,v in
                    (np.unique(s,return_counts=True) for s in sig[1:])]
    der = [Counter() for _ in range(32)]
    for k in range(1,16):
        for v,m in freq[k].items():
            for j in range(1,31//k+1):
                der[k*j][v*j] += k*m
    H = [Counter({0:1})]
    for n in range(1,32):
        z = Counter()
        for d in range(1,n+1):
            for v,m in der[d].items():
                for e,b in H[n-d].items():
                    z[v+e] += m*b
        assert all(m%n==0 for m in z.values())
        H.append(Counter({v:m//n for v,m in z.items()}))
    B = Counter()
    for v,m in freq[16].items():
        B[2*v] += comb(m+1,2)
        for e,b in freq[16].items():
            if v<e:
                B[v+e] += m*b
    return H[31],B
UC,BC = census()
assert (sum(UC.values()),sum(BC.values())) == (82270184950,27702225271)

@cache
def count(pr):
    return prod(comb(R[k]+m-1,m) for k,m in Counter(pr).items())
plans = []
for pr in parts(31):
    m = pr.count(1)
    r = pr[m:]
    a,b = min(((r[:i],r[i:]) for i in range(len(r)+1)),
              key=lambda ab:(max(map(count,ab)),count(ab[0])*count(ab[1]),
                             abs(sum(ab[0])-sum(ab[1]))))
    flip = sum(b)>sum(a)
    plans.append((m,b if flip else a,a if flip else b,flip))
assert len(plans)==6158

@cache
def table(k,j):
    return np.array([comb(i,j) for i in range(R[k]+j-1)],dtype=np.int64)
def decode(part,ranks):
    rank = np.array(ranks,dtype=np.int64,copy=True)
    ids = []
    for k,m in Counter(part).items():
        base = comb(R[k]+m-1,m)
        r = rank%base
        rank //= base
        if m==1:
            ids.append(r)
        else:
            group = []
            for j in range(m,0,-1):
                tab = table(k,j)
                v = np.searchsorted(tab,r,side="right")-1
                group.append(v-j+1)
                r = r-tab[v]
            ids.extend(reversed(group))
    assert not np.any(rank)
    return ids

@lru_cache(maxsize=32)
def groups(part,joint):
    if len(part)==1:
        v = sig[part[0]]
    else:
        n = count(part)
        v = np.zeros(n,dtype=np.int16)
        for i in range(0,n,8192):
            r = np.arange(i,min(i+8192,n))
            for k,j in zip(part,decode(part,r)):
                v[i:i+len(r)] += sig[k][j]
    if not joint:
        v = v//32
    return {int(l):np.flatnonzero(v==l).astype(np.int32) for l in np.unique(v)}

@lru_cache(maxsize=32)
def features(part,joint,l,lo,hi):
    r = groups(part,joint)[l][lo:hi]
    if part==(16,):
        return r,r,r,tuple(f[16][r] for f in F)
    ids = decode(part,r)
    polys = []
    for f,s in zip(F,S):
        x = np.ones((len(r),1),dtype=u)
        for k,j in zip(part,ids):
            h = np.column_stack((s[k][j],P-f[k][j])).astype(u)
            y = np.zeros((len(r),x.shape[1]+k),dtype=u)
            for d in range(k+1):
                y[:,d:d+x.shape[1]] += h[:,d,None]*x
            x = y%P
        polys.append(x.astype(np.uint32))
    return r,ids[0] if ids else r,ids[-1] if ids else r,tuple(polys)

@cache
def kernels(bic,m,a,b):
    out = []
    for w in W:
        if bic:
            out.append(np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                                 for i in range(1,17)],dtype=u))
        else:
            v = [sum((-1)**j*comb(m,j)*pow(w[1],m-j,P)*w[1+d+j]
                     for j in range(m+1))%P for d in range(a+b+1)]
            out.append(np.array([v[i:i+b+1] for i in range(a+1)],dtype=u))
    return out

native = None
def build_native(folder):
    global native
    cc = which("c++") or which("g++") or which("clang++")
    if not cc:
        print("No C++ compiler: using exact NumPy kernel",flush=True)
        return
    cpp = Path(folder)/"kernel.cpp"
    so = Path(folder)/"kernel.so"
    cpp.write_text("""
#include <cstdint>
#include <cstdio>
#include <vector>
#include <string>
#include <stdexcept>
using U=uint32_t; using V=uint64_t;
constexpr U P=998244353, NINV=NNN;
static inline U reduce(V s) {
    U m=U(s)*NINV;
    V r=(s>>32)+((V(m)*P)>>32)+(U(s)!=0);
    if(r>=4ull*P)r-=4ull*P;
    if(r>=2ull*P)r-=2ull*P;
    if(r>=P)r-=P;
    return U(r);
}
template<int D>
void calc(const U*x,const U*g,U*y,int n,int a) {
    for(int j=0;j<n;j++,x+=D,y+=a) {
        int i=0;
        for(;i+16<=a;i+=16) {
            V v[16]={};
            for(int d=0;d<D;d++) for(int t=0;t<16;t++)
                v[t]+=V(x[d])*g[d*a+i+t];
            for(int t=0;t<16;t++)y[i+t]=reduce(v[t]);
        }
        for(;i<a;i++) {
            V s=0; for(int d=0;d<D;d++)s+=V(x[d])*g[d*a+i];
            y[i]=reduce(s);
        }
    }
}
extern "C" void dots(const U*x,const U*g,U*y,int n,int a,int d) {
#define K(k) case k:calc<k>(x,g,y,n,a);break;
    switch(d){K(1) K(2) K(3) K(4) K(5) K(6) K(7) K(8)
              K(9) K(10) K(11) K(12) K(13) K(14) K(15) K(16)}
}
struct Sink {
    FILE*f[64]={}; std::vector<V> b[64]; V cnt[64]={}; bool err=false;
    ~Sink(){for(int i=0;i<64;i++)if(f[i])fclose(f[i]);}
    void flush(int i) {
        auto &v=b[i];
        if(v.size()&&fwrite(v.data(),sizeof(V),v.size(),f[i])!=v.size())err=true;
        v.clear();
    }
};
extern "C" void* create(const char*dir) {
    auto s=new Sink;
    for(int i=0;i<64;i++){
        std::string p=std::string(dir)+"/"+std::to_string(i);
        s->f[i]=fopen(p.c_str(),"wb");
        if(!s->f[i]){delete s;return nullptr;}
        s->b[i].reserve(4096);
    }
    return s;
}
extern "C" int append(Sink*s,const V*x,int n) {
    for(int j=0;j<n;j++){int i=x[j]>>56;s->cnt[i]++;
        s->b[i].push_back(x[j]);if(s->b[i].size()==4096)s->flush(i);}
    return !s->err;
}
extern "C" void counts(Sink*s,V*out){for(int i=0;i<64;i++)out[i]=s->cnt[i];}
extern "C" int finish(Sink*s) {
    for(int i=0;i<64;i++){s->flush(i);if(fflush(s->f[i]))s->err=true;}
    bool ok=!s->err;delete s;return ok;
}
""".replace("NNN",str((-pow(P,-1,1<<32))%(1<<32))),encoding="ascii")
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(cpp),"-o",str(so)],check=True)
    native = ct.CDLL(str(so.resolve()))
    ptr = ct.c_void_p
    native.dots.argtypes = [ptr,ptr,ptr,ct.c_int,ct.c_int,ct.c_int]
    native.dots.restype = None
    native.create.argtypes,native.create.restype = [ct.c_char_p],ptr
    native.append.argtypes = [ptr,ptr,ct.c_int]
    native.counts.argtypes,native.counts.restype = [ptr,ptr],None
    native.finish.argtypes = [ptr]
    rng = np.random.default_rng(312016)
    for d in range(1,17):
        x = rng.integers(0,P,(19,d),dtype=np.uint32)
        g = rng.integers(0,P,(d,37),dtype=np.uint32)
        x[0,:]=P-1
        g[:,0]=P-1
        assert np.array_equal(evaluate(x,mont(g)),
                              x.astype(u)@g.astype(u)%P)

def mont(g):
    g = np.ascontiguousarray(g,dtype=u)
    return ((g<<32)%P).astype(np.uint32) if native else g
def evaluate(x,g):
    if not native:
        return x.astype(u)@g%P
    n,d=x.shape
    assert 1<=d<=16 and x.flags.c_contiguous and g.flags.c_contiguous
    y=np.empty((n,g.shape[1]),dtype=np.uint32)
    native.dots(x.ctypes.data,g.ctypes.data,y.ctypes.data,n,g.shape[1],d)
    return y
def transform(x,k):
    z = np.zeros((len(x),k.shape[1]),dtype=u)
    for d in range(0,x.shape[1],16):
        z += x[:,d:d+16].astype(u)@k[d:d+16]%P
    return mont((z%P).T)

def blocks(selected,joint,allowed=None):
    wanted_pid = None if allowed is None else {t[0] for t in allowed}
    for pid in range(-1,len(plans)):
        if wanted_pid is not None and pid not in wanted_pid:
            continue
        bic = pid==-1
        m,a,b,flip = (0,(16,),(16,),False) if bic else plans[pid]
        low,high = m+len(a)+len(b),m+sum(k-1 for k in a+b)
        target = [l for l in selected if low <= (l//32 if joint else l) <= high]
        if not target:
            continue
        ga,gb = groups(a,joint),groups(b,joint)
        K = kernels(bic,m,sum(a),sum(b))
        for total in target:
            for la,ais in ga.items():
                lb = total-(32 if joint else 1)*m-la
                if lb not in gb or (bic and la>lb):
                    continue
                bjs = gb[lb]
                for i in range(0,len(ais),256):
                    tag = (pid,total,la,i//512) if bic else (pid,0,0,0)
                    if allowed is not None and tag not in allowed:
                        continue
                    ai,af,al,A = features(a,joint,la,i,min(i+256,len(ais)))
                    G = [transform(x,k) for x,k in zip(A,K)]
                    for j in range(i if bic and la==lb else 0,len(bjs),2048):
                        bj,bf,bl,B = features(b,joint,lb,j,min(j+2048,len(bjs)))
                        ok = None
                        if bic and la==lb or not bic and not flip and a and b and a[-1]==b[0]:
                            if bf.max()<al.min():
                                continue
                            ok = bf[:,None]>=al[None,:]
                        elif not bic and flip and a and b and a[0]==b[-1]:
                            if bl.min()>af.max():
                                continue
                            ok = bl[:,None]<=af[None,:]
                        v0,v1 = (evaluate(x,g) for x,g in zip(B,G))
                        yield tag,total,ai,bj,ok,(v0.astype(u)<<32)|v1

def encoding(pid,i,j):
    if pid==-1:
        return ("B",tuple(sorted((int(code[16][i]),int(code[16][j])))))
    m,a,b,_ = plans[pid]
    ids = decode(a,[i])+decode(b,[j])
    return ("U",tuple(sorted((2,)*m+tuple(int(code[k][v[0]]) for k,v in zip(a+b,ids)))))

@cache
def children(word):
    depth=v=0
    out=[]
    for bit in bin(word)[3:-1]:
        v=2*v+int(bit)
        depth+=1 if bit=="1" else -1
        if not depth:
            out.append(v)
            v=0
    assert depth==0
    return tuple(out)
def coeff(tree,w):
    bits=comb(w+31,31).bit_length()+1
    mask=(1<<((w+1)*bits))-1
    @cache
    def cond(kids):
        row=[1<<(i*bits) for i in range(w+1)]
        for t in kids:
            s,f=cond(children(t))
            row=[v*(s-z)&mask for v,z in zip(row,f)]
        return sum(row)&mask,row
    typ,enc=tree
    v=cond(enc if typ=="U" else children(enc[0])+(enc[1],))[0]
    cond.cache_clear()
    return [(v>>(bits*i))&((1<<bits)-1) for i in range(w+1)]

def paircount(hits):
    if not len(hits):
        return 0
    runs=np.diff(np.r_[0,np.flatnonzero(np.diff(hits)!=1)+1,len(hits)])
    return int(np.sum(runs*(runs+1)//2))
def population(selected,joint):
    return tuple(sum(n for k,n in d.items() if (k if joint else k//32) in selected)
                 for d in (UC,BC))

def run(selected,joint=False):
    selected=tuple(sorted(selected))
    exp=population(selected,joint)
    N=sum(exp)
    assert N>0
    if 8*N>min(18_000_000_000,disk_usage(".").free//4):
        raise ValueError("stratum batch exceeds scratch budget")
    t0=monotonic()
    print("START",("joint" if joint else "leaves"),selected,exp,flush=True)
    obs=[Counter(),Counter()]
    with TemporaryDirectory(prefix="ps32-keys-",dir=".") as tmp:
        paths=[Path(tmp)/str(i) for i in range(64)]
        ptr = native.create(str(tmp).encode()) if native else None
        if native and not ptr:
            raise OSError("cannot open bucket files")
        hs = [] if native else [p.open("xb") for p in paths]
        cnt=np.zeros(64,dtype=u)
        def snapshot():
            if native:
                native.counts(ptr,cnt.ctypes.data)
            return cnt.copy()
        tags=[]
        ends=[]
        try:
            for tag,total,ai,bj,ok,x in blocks(selected,joint):
                if not tags or tags[-1]!=tag:
                    if tags:
                        ends.append(snapshot())
                    tags.append(tag)
                v=x.ravel() if ok is None else x[ok]
                obs[int(tag[0]==-1)][total]+=len(v)
                if native:
                    if not native.append(ptr,v.ctypes.data,len(v)):
                        raise OSError("bucket write failed")
                else:
                    bucket=(v>>56).astype(np.uint8)
                    counts=np.bincount(bucket,minlength=64)
                    cnt+=counts.astype(u)
                    z=v[np.argsort(bucket,kind="stable")]
                    end=0
                    for i in np.flatnonzero(counts):
                        stop=end+counts[i]
                        z[end:stop].tofile(hs[i])
                        end=stop
            ends.append(snapshot())
        finally:
            if native and not native.finish(ptr):
                raise OSError("bucket flush failed")
            for h in hs:
                h.close()
        for l in selected:
            assert (obs[0][l],obs[1][l])==population([l],joint)
        assert sum(p.stat().st_size for p in paths)==8*N
        ends=np.asarray(ends,dtype=u)
        wanted=defaultdict(set)
        n1=n2=0
        digest=sha256()
        for bucket,path in enumerate(paths):
            v=np.fromfile(path,dtype=u)
            v.sort()
            digest.update(v.astype("<u8",copy=False).data)
            first=v>>32
            n1+=paircount(np.flatnonzero(first[1:]==first[:-1]))
            del first
            hit=np.flatnonzero(v[1:]==v[:-1])
            n2+=paircount(hit)
            if len(hit):
                keys=np.unique(v[hit])
                raw=np.fromfile(path,dtype=u)
                for key in keys:
                    for loc in np.flatnonzero(raw==key):
                        which_tag=np.searchsorted(ends[:,bucket],loc,side="right")
                        wanted[tags[which_tag]].add(int(key))
        print("SIEVE",selected,"N",N,"q3 pairs",n1,"q3,q9 pairs",n2,
              "SHA256",digest.hexdigest(),flush=True)
    trees=defaultdict(list)
    if wanted:
        for tag,l,ai,bj,ok,x in blocks(selected,joint,wanted):
            for key in wanted[tag]:
                hit=x==key
                if ok is not None:
                    hit &= ok
                for j,i in zip(*np.nonzero(hit)):
                    trees[key].append(encoding(tag[0],int(ai[i]),int(bj[j])))
    assert sum(comb(len(v),2) for v in trees.values())==n2
    for key,group in trees.items():
        for a,b in combinations(group,2):
            assert a!=b
            for w in (16,32,64,128,256,496):
                x,y=coeff(a,w),coeff(b,w)
                d=next((i for i in range(w+1) if x[i]!=y[i]),None)
                if d is not None:
                    print("DIFFERENT", (key>>32,key&0xffffffff),a,b,d,x[d],y[d],flush=True)
                    break
            else:
                for j in range(1,33):
                    for i in range(496,j-1,-1):
                        x[i]-=x[i-j]
                print("COUNTEREXAMPLE",a,b,"numerator ascending",x,flush=True)
    elapsed=monotonic()-t0
    print("FINISHED",selected,"seconds",round(elapsed,2),flush=True)
    return elapsed,N
'''

start = monotonic()
blob = src.encode("ascii")
print("portable source SHA256:", sha256(blob).hexdigest(),
      "zlib/base85:", b85encode(compress(blob, 9)).decode(), flush=True)
with TemporaryDirectory(prefix="ps32-native-", dir=".") as tmp:
    module = Path(tmp)/"sieve32.py"
    module.write_bytes(blob)
    sys.path.insert(0, str(module.parent.resolve()))
    import sieve32 as s
    s.build_native(tmp)
    print("D32:", s.den, "native validated:", s.native is not None, flush=True)
    rate = None
    for l in (22, 21, 9, 20, 10):
        n = sum(s.population([l], False))
        if 8*n > min(18_000_000_000, s.disk_usage(".").free//4):
            break
        if rate is not None and monotonic()-start + 1.35*n/rate + 8 > 285:
            break
        dt, n = s.run([l])
        rate = n/dt if rate is None else min(rate, n/dt)
print("turn elapsed:", round(monotonic()-start, 2))
```

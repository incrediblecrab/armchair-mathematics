```python
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import shutil
import subprocess
import numpy as np

start = monotonic()
FIRST = 139
P, M, H = 998244353, 1021, 65521
U = np.uint64
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
assert den == (351839196,497497185)
params = ((3,M,(421,593,39,817,159)), (7,H,(3911,681,503,17011,27827)))

@cache
def children(word):
    depth = v = 0
    kids = []
    for c in bin(word)[3:-1]:
        v = 2*v+int(c)
        depth += 1 if c=="1" else -1
        if not depth:
            kids.append(v)
            v = 0
    assert depth==0
    return tuple(kids)

@cache
def small(word,h):
    q,p,weights = params[h]
    def mul(a,b):
        z = [0]*min(6,len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b[:len(z)-i]):
                z[i+j] = (z[i+j]+x*y)%p
        return z
    def functional(a):
        a = a+[0]*(6-len(a))
        d = [0]
        for j in range(1,6):
            d.append((j*a[j]-sum(d[i]*a[j-i] for i in range(1,j)))%p)
        return sum(x*y for x,y in zip(d[1:],weights))%p
    n = word.bit_length()//2
    assert n<=5
    f,b = [0,1],[1]
    for k in children(word):
        g,s,c,_ = small(k,h)
        f = mul(f,[s]+[-x for x in g[1:]])
        b = mul(b,c)
    s = sum(x*pow(1-pow(q,j,p),-1,p) for j,x in enumerate(f) if j)%p
    whole = b+[0]*(n+1-len(b))
    whole[n] = (whole[n]+s)%p
    return f,s,whole,(functional(whole)-functional(b))%p

R = [0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,235381]
W = [[0]+[pow(1-pow(q,j,P),-1,P) for j in range(1,33)] for q in (3,9)]
def make():
    code = [None,np.array([2],dtype=U)]
    last = [None,np.array([0],dtype=np.int8)]
    idx = [None,np.array([0],dtype=np.int32)]
    cor = [None,np.array([[small(2,h)[3] for h in range(2)]],dtype=np.int32)]
    sig = [None,cor[1].copy()]
    F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
    S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]
    for n in range(2,17):
        code.append(np.empty(R[n],dtype=U))
        last.append(np.empty(R[n],dtype=np.int8))
        idx.append(np.empty(R[n],dtype=np.int32))
        sig.append(np.empty((R[n],2),dtype=np.int32))
        for f in F:
            f.append(np.empty((R[n],n),dtype=np.uint32))
        pos = 0
        for k in range(1,n):
            t = n-k
            e = np.flatnonzero(last[t]<=k)
            lo = np.where(last[t][e]==k,idx[t][e],0)
            m = R[k]-lo.astype(np.int64)
            ii = np.repeat(e,m)
            jj = np.arange(len(ii))-np.repeat(np.cumsum(m)-m-lo,m)
            for o in range(0,len(ii),4096):
                i,j = ii[o:o+4096],jj[o:o+4096]
                sl = slice(pos,pos+len(i))
                code[n][sl] = (((code[t][i]>>1)<<(2*k))|code[k][j])<<1
                last[n][sl],idx[n][sl] = k,j
                sig[n][sl] = sig[t][i]+sig[k][j]-(cor[t][i] if t<=5 else 0)
                for f,s in zip(F,S):
                    x = f[t][i].astype(U)
                    a = np.column_stack((s[k][j],P-f[k][j])).astype(U)
                    y = np.zeros((len(i),n),dtype=U)
                    for d in range(t):
                        y[:,d:d+k+1] += x[:,d,None]*a
                    f[n][sl] = y%P
                pos += len(i)
        assert pos==R[n]==np.unique(code[n]).size
        if n<=5:
            cor.append(np.array([[small(int(v),h)[3] for h in range(2)]
                                 for v in code[n]],dtype=np.int32))
            sig[n] += cor[n]
        sig[n] %= np.array([M,H],dtype=np.int32)
        for f,s,w in zip(F,S,W):
            s.append((f[n].astype(U)@np.array(w[1:n+1],dtype=U)%P).astype(np.uint32))
    return code[16],sig[16],[f[16] for f in F]

code,sig,F = make()
order = np.lexsort((sig[:,1],sig[:,0]))
enc,sig = code[order],sig[order]
e = np.r_[0,np.flatnonzero(np.any(sig[:-1]!=sig[1:],axis=1))+1,len(sig)].astype(np.int32)
group = sig[e[:-1]]
prim = np.searchsorted(group[:,0],np.arange(M+1)).astype(np.int32)
sec = group[:,1].copy()
freq = np.bincount(sig[:,0],minlength=M)
sizes = [sum(comb(int(freq[a])+1,2) if a==b else int(freq[a])*int(freq[b])
             for a in range(M) for b in [(s-a)%M] if a<=b) for s in range(M)]
assert sum(sizes)==27702225271 and sum(sizes[:139])==3748640891
print("D32:",den,"half signature groups:",len(group),"start shard:",FIRST,flush=True)

X,G = [],[]
for f,w in zip(F,W):
    x = f[order].astype(U)
    k = np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                  for i in range(1,17)],dtype=U)
    g = x@k%P
    X.append(np.ascontiguousarray(x,dtype=np.uint32))
    G.append(np.ascontiguousarray((g<<32)%P,dtype=np.uint32))
del x,g,F
# Block the right-hand factors by signature group. A short tail never
# reads into the next group, and no inferred tile ordinal is used.
nblocks = (np.diff(e)+15)//16
block0 = np.r_[0,np.cumsum(nblocks)].astype(np.int32)
packed = np.zeros((int(block0[-1]),16,16),dtype=np.uint32)
for k,(lo,hi) in enumerate(zip(e[:-1],e[1:])):
    t = np.zeros((16*int(nblocks[k]),16),dtype=np.uint32)
    t[:hi-lo] = X[0][lo:hi]
    packed[block0[k]:block0[k+1]] = t.reshape(-1,16,16).transpose(0,2,1)

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using D=uint32_t;using V=uint64_t;
constexpr D P=998244353,MI=INVERSE;
static inline D red(V s) {
    D m=D(s)*MI;
    V r=(s>>32)+(V(m)*P>>32)+(D(s)!=0);
    if(r>=4ull*P)r-=4ull*P;
    if(r>=2ull*P)r-=2ull*P;
    if(r>=P)r-=P;
    return D(r);
}
static inline D scalar(const D*g,const D*x) {
    V s=0;for(int d=0;d<16;d++)s+=V(g[d])*x[d];return red(s);
}
static inline void wide(const D*g,const D*x,D*out) {
    V s[16]={};
    for(int d=0;d<16;d++)for(int k=0;k<16;k++)s[k]+=V(g[d])*x[16*d+k];
    for(int k=0;k<16;k++)out[k]=red(s[k]);
}
struct T{int a,b;};
extern "C" int run(int sh,int only,const int*pr,const int*sec,const int*e,
 const int*bo,const D*packed,const D*x0,const D*g0,const D*x1,const D*g1,
 V*stats,V*out,int cap){
    std::vector<std::vector<T>> bins(65521);
    for(int a=0;a<1021;a++){
        int b=sh-a;if(b<0)b+=1021;if(a>b)continue;
        for(int i=pr[a];i<pr[a+1];i++)for(int j=(a==b?i:pr[b]);j<pr[b+1];j++){
            int h=sec[i]+sec[j];if(h>=65521)h-=65521;
            if(only<0||only==h)bins[h].push_back({i,j});
        }
    }
    V trees=0,one=0,two=0,nb=0,largest=0;
    std::vector<D> keys,head,next;
    std::vector<V> ids;
    for(const auto&tiles:bins){
        if(tiles.empty())continue;
        V n=0;
        for(auto[a,b]:tiles){
            V na=e[a+1]-e[a],nd=e[b+1]-e[b];
            n+=a==b?na*(na+1)/2:na*nd;
        }
        trees+=n;nb++;largest=std::max(largest,n);
        if(n==1)continue;
        if(n>0x3fffffffu)return 1;
        keys.resize(n);ids.resize(n);D pos=0;
        for(auto[a,b]:tiles){
            if(e[a+1]-e[a]>e[b+1]-e[b])std::swap(a,b);
            for(int j=e[b],blk=bo[b];j<e[b+1];j+=16,blk++){
                const D*xx=packed+256ull*blk;
                int stop=std::min(j+16,e[b+1]);
                int iend=a==b?stop:e[a+1];
                for(int i=e[a];i<iend;i++){
                    int l=a==b?std::max(i,j):j;
                    D val[16];wide(g0+16*i,xx,val);
                    for(int t=l;t<stop;t++){
                        keys[pos]=val[t-j];ids[pos++]=(V(i)<<32)|D(t);
                    }
                }
            }
        }
        if(pos!=n)return 2;
        D slots=1;while(slots<n)slots*=2;
        head.assign(slots,~D(0));next.resize(n);
        for(D i=0;i<n;i++){
            D v=keys[i],h=v&(slots-1),old=head[h];head[h]=i;next[i]=old;
            for(D j=old;j!=~D(0);j=next[j]){
                if(keys[j]!=v)continue;
                one++;
                V id=ids[i],jd=ids[j];
                if(id==jd)return 3;
                auto ev=[&](V r,const D*g,const D*x){
                    return scalar(g+16*(r>>32),x+16*D(r));
                };
                if(ev(id,g0,x0)!=v||ev(jd,g0,x0)!=v)return 4;
                D z=ev(id,g1,x1);
                if(z==ev(jd,g1,x1)){
                    if(two<V(cap)){
                        out[3*two]=id;out[3*two+1]=jd;out[3*two+2]=(V(v)<<32)|z;
                    }
                    two++;
                }
            }
        }
    }
    stats[0]=trees;stats[1]=one;stats[2]=two;stats[3]=nb;stats[4]=largest;
    return 0;
}
'''.replace("=INVERSE","="+str((-pow(P,-1,1<<32))%(1<<32)))

def coeff(pair,w):
    bits = comb(w+31,31).bit_length()+1
    mask = (1<<((w+1)*bits))-1
    @cache
    def cond(kids):
        row = [1<<(c*bits) for c in range(w+1)]
        for t in kids:
            s,v = cond(children(t))
            row = [a*(s-b)&mask for a,b in zip(row,v)]
        return sum(row)&mask,row
    val = cond(children(pair[0])+(pair[1],))[0]
    cond.cache_clear()
    return [(val>>(bits*j))&((1<<bits)-1) for j in range(w+1)]

rinv = pow(1<<32,-1,P)
with TemporaryDirectory(prefix="ps32-direct-") as tmp:
    path = Path(tmp)
    (path/"b.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(path/"b.cpp"),"-o",str(path/"b.so")],check=True)
    lib = C.CDLL(str(path/"b.so"))
    lib.run.argtypes = [C.c_int]*2+[C.c_void_p]*11+[C.c_int]
    lib.run.restype = C.c_int
    def run(sh,only=-1):
        stats = np.empty(5,dtype=U)
        cap = 4
        while True:
            out = np.empty((cap,3),dtype=U)
            err = lib.run(sh,only,*(v.ctypes.data for v in
                          (prim,sec,e,block0,packed,X[0],G[0],X[1],G[1],stats,out)),cap)
            assert not err,(sh,only,err)
            n,n1,n2,nfine,maxbin = map(int,stats)
            if n2<=cap:
                break
            cap = n2
        if only<0:
            assert n==sizes[sh]
        for i,j,key in out[:n2]:
            pairs = []
            for ij in (i,j):
                a,b = divmod(int(ij),1<<32)
                vv = [sum(int(g[a,d])*int(x[b,d]) for d in range(16))*rinv%P
                      for g,x in zip(G,X)]
                assert (vv[0]<<32)|vv[1]==int(key)
                pairs.append(tuple(sorted((int(enc[a]),int(enc[b])))))
            a,b = pairs
            assert a!=b
            for w in (16,32,64,128,256,496):
                v,z = coeff(a,w),coeff(b,w)
                d = next((i for i in range(w+1) if v[i]!=z[i]),None)
                if d is not None:
                    print("DIFFERENT B",sh,divmod(int(key),1<<32),a,b,d,v[d],z[d],flush=True)
                    break
            else:
                for k in range(1,33):
                    for i in range(496,k-1,-1):
                        v[i] -= v[i-k]
                print("COUNTEREXAMPLE B",a,b,"numerator ascending:",v,flush=True)
        return sh,n,n1,n2,nfine,maxbin

    # Independent reference, including all records and all ties in a
    # nontrivial bin of the specific primary shard that failed last turn.
    tiles = defaultdict(list)
    size = defaultdict(int)
    for a in range(M):
        b = (139-a)%M
        if a>b:
            continue
        for i in range(prim[a],prim[a+1]):
            for j in range(i if a==b else prim[b],prim[b+1]):
                h = (int(sec[i])+int(sec[j]))%H
                tiles[h].append((i,j))
                na,nb = int(e[i+1]-e[i]),int(e[j+1]-e[j])
                size[h] += comb(na+1,2) if i==j else na*nb
    assert sum(size.values())==sizes[139]
    h = min(size,key=lambda v:abs(size[v]-150000))
    blocks = []
    for i,j in tiles[h]:
        l,r = slice(e[i],e[i+1]),slice(e[j],e[j+1])
        vv = [(g[l].astype(U)*rinv%P)@x[r].astype(U).T%P for g,x in zip(G,X)]
        z = (vv[0]<<32)|vv[1]
        blocks.append(z[np.triu_indices(len(z))] if i==j else z.ravel())
    v = np.concatenate(blocks)
    def ties(keys):
        _,c = np.unique(keys,return_counts=True)
        return int((c*(c-1)//2).sum())
    ref = (len(v),ties(v>>32),ties(v))
    result = run(139,h)
    assert result[1:4]==ref,(h,ref,result)
    print("verified independent shard-139 reference bin",h,
          "(trees, q3 pairs, two-point pairs):",ref,flush=True)
    del v,blocks,tiles,size

    total = ties1 = ties2 = fine = largest = 0
    digest = sha256()
    perf = []
    end = FIRST
    with ThreadPoolExecutor(max_workers=2) as pool:
        while end<M:
            if perf and monotonic()-start+max(6,2*max(perf[-8:]))>282:
                break
            tick = monotonic()
            for row in pool.map(run,range(end,min(M,end+2))):
                sh,n,n1,n2,nfine,maxbin = row
                total += n
                ties1 += n1
                ties2 += n2
                fine += nfine
                largest = max(largest,maxbin)
                digest.update(np.array(row,dtype="<u8").tobytes())
                end = sh+1
            perf.append(monotonic()-tick)
            if len(perf)==1 or len(perf)%32==0:
                print("through shard",end-1,"trees",total,"within-bin ties",ties1,ties2,
                      "seconds",round(monotonic()-start,2),flush=True)
    assert total==sum(sizes[FIRST:end])
    print("B SHARDS [start,end):",(FIRST,end),"verified trees:",total,
          "refined nonempty strata:",fine,"largest:",largest,
          "within-stratum q3, two-point tied pairs:",ties1,ties2,
          "index digest:",digest.hexdigest(),"B suffix remaining:",sum(sizes[end:]),
          "elapsed:",round(monotonic()-start,2),flush=True)
```

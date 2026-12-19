```python
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np

start = monotonic()
FIRST = 139
P, M, H = 998244353, 1021, 65521
U = np.uint64
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
assert den == (351839196,497497185)

# The primary shard is exactly turn 7's. Within it use a second *necessary*
# equality: another linear functional of tB'/B through order 5, this time
# evaluating the pruning polynomials at q=7 modulo 65521. Both functionals
# are additive across central halves. The proof uses
# deg(D_r C_r) <= binom(r,2) < phi(32-r) for r=1,...,5.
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
    assert not depth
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
    corr = [None,np.array([[small(2,h)[3] for h in range(2)]],dtype=np.int32)]
    sig = [None,corr[1].copy()]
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
                sig[n][sl] = sig[t][i]+sig[k][j]-(corr[t][i] if t<=5 else 0)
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
            corr.append(np.array([[small(int(v),h)[3] for h in range(2)]
                                  for v in code[n]],dtype=np.int32))
            sig[n] += corr[n]
        sig[n] %= np.array([M,H],dtype=np.int32)
        for f,s,w in zip(F,S,W):
            s.append((f[n].astype(U)@np.array(w[1:n+1],dtype=U)%P).astype(np.uint32))
    return code[16],sig[16],[f[16] for f in F]

code,sig,F = make()
order = np.lexsort((sig[:,1],sig[:,0]))
enc,sig = code[order],sig[order]
e = np.r_[0,np.flatnonzero(np.any(sig[:-1]!=sig[1:],axis=1))+1,len(sig)].astype(np.int32)
grp = sig[e[:-1]]
primary = np.searchsorted(grp[:,0],np.arange(M+1)).astype(np.int32)
secondary = grp[:,1].copy()
freq = np.bincount(sig[:,0],minlength=M)
sizes = [sum(comb(int(freq[a])+1,2) if a==b else int(freq[a])*int(freq[b])
             for a in range(M) for b in [(s-a)%M] if a<=b) for s in range(M)]
assert sum(sizes)==27702225271 and sum(sizes[:FIRST])==3748640891
print("D32:",den,"distinct half signatures:",len(grp),"first remaining shard:",FIRST,
      flush=True)

XX,GG = [],[]
for f,w in zip(F,W):
    x = f[order].astype(U)
    k = np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                  for i in range(1,17)],dtype=U)
    g = x@k%P
    XX.append(np.ascontiguousarray(x,dtype=np.uint32))
    GG.append(np.ascontiguousarray((g<<32)%P,dtype=np.uint32))
# Padding permits a fixed-width SIMD dot at the end of a group. Only the
# actual group's results are admitted, never the padding.
XT = np.ascontiguousarray(np.pad(XX[0].T,((0,0),(0,32))))
del x,g,F

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <utility>
#include <cassert>
using D=uint32_t;using V=uint64_t;
constexpr D P=998244353,MI=INVERSE;
static inline D red(V s){
    D m=D(s)*MI;
    V r=(s>>32)+(V(m)*P>>32)+(D(s)!=0);
    if(r>=4ull*P)r-=4ull*P;
    if(r>=2ull*P)r-=2ull*P;
    if(r>=P)r-=P;
    return D(r);
}
static inline D scalar(const D*g,const D*x){
    V s=0;for(int k=0;k<16;k++)s+=V(g[k])*x[k];return red(s);
}
template<int L> static inline void wide(const D*g,const D*x,int stride,D*out){
    V s[L]={};
    for(int k=0;k<16;k++){
        D t=g[k];
        for(int j=0;j<L;j++)s[j]+=V(t)*x[k*stride+j];
    }
    for(int j=0;j<L;j++)out[j]=red(s[j]);
}
struct Tile{int i,n,j,m;bool diag;D end;};
static std::pair<int,int> locate(const std::vector<Tile>&a,D ord){
    auto it=std::upper_bound(a.begin(),a.end(),ord,
        [](D z,const Tile&t){return z<t.end;});
    const Tile&t=*it;
    D k=ord-(it==a.begin()?0:(it-1)->end);
    if(!t.diag)return {t.i+int(k/t.m),t.j+int(k%t.m)};
    int lo=0,hi=t.n;
    auto pre=[&](int i)->V{return V(i)*(2*t.n-i+1)/2;};
    while(hi-lo>1){int m=(hi+lo)/2;if(pre(m)<=k)lo=m;else hi=m;}
    return {t.i+lo,t.j+lo+int(k-pre(lo))};
}
extern "C" int check(const D*g,const D*x,int stride,D*out){
    wide<32>(g,x,stride,out);return 1;
}
extern "C" int run(int sh,const int*prim,const int*sec,const int*e,int N,
 const D*xt,const D*x0,const D*g0,const D*x1,const D*g1,V*st,V*rec,int cap){
    std::vector<std::vector<Tile>> bins(65521);
    for(int a=0;a<1021;a++){
        int b=sh-a;if(b<0)b+=1021;if(a>b)continue;
        for(int i=prim[a];i<prim[a+1];i++)
        for(int j=(a==b?i:prim[b]);j<prim[b+1];j++){
            int s=sec[i]+sec[j];if(s>=65521)s-=65521;
            int lo=e[i],hi=e[j],n=e[i+1]-lo,m=e[j+1]-hi;
            if(n>m){std::swap(lo,hi);std::swap(n,m);}
            auto& v=bins[s];V cnt=i==j?V(n)*(n+1)/2:V(n)*m;
            V end=(v.empty()?0:v.back().end)+cnt;
            if(end>=V(1)<<32)return 1;
            v.push_back({lo,n,hi,m,i==j,D(end)});
        }
    }
    V trees=0,one=0,two=0,nonempty=0,maxbin=0;
    std::vector<D> keys;
    std::vector<V> seen,repeat,cand;
    for(auto &tiles:bins){
        if(tiles.empty())continue;
        D n=tiles.back().end;nonempty++;maxbin=std::max<V>(maxbin,n);
        trees+=n;
        if(n==1)continue; // sole member of an S_T-invariant stratum
        keys.resize(n+32);
        D pos=0;
        for(const auto&t:tiles){
            for(int i=t.i;i<t.i+t.n;i++){
                int j=t.diag?i:t.j,stop=t.j+t.m;
                const D*g=g0+16*i;
                for(;j+32<=stop;j+=32,pos+=32)wide<32>(g,xt+j,N+32,&keys[pos]);
                int rem=stop-j;
                if(rem>8)wide<32>(g,xt+j,N+32,&keys[pos]);
                else if(rem>2)wide<8>(g,xt+j,N+32,&keys[pos]);
                else for(int k=0;k<rem;k++)keys[pos+k]=scalar(g,x0+16*(j+k));
                pos+=rem;
            }
            if(pos!=t.end)return 2;
        }
        // Only a repeated low-bit address can contain an equal q=3 pair.
        // Sort full residues with recoverable ordinals for those addresses.
        D words=1;while(V(words)*64<12ull*n && words<(1u<<20))words*=2;
        seen.assign(words,0);repeat.assign(words,0);
        D mask=words*64-1;
        for(D i=0;i<n;i++){
            D z=keys[i]&mask;V b=V(1)<<(z&63);
            repeat[z>>6]|=seen[z>>6]&b;seen[z>>6]|=b;
        }
        cand.clear();
        for(D i=0;i<n;i++){
            D z=keys[i]&mask;
            if((repeat[z>>6]>>(z&63))&1)cand.push_back((V(keys[i])<<32)|i);
        }
        std::sort(cand.begin(),cand.end());
        for(size_t i=0;i<cand.size();){
            size_t j=i+1;while(j<cand.size()&&(cand[j]>>32)==(cand[i]>>32))j++;
            if(j-i>1){
                one+=V(j-i)*(j-i-1)/2;
                std::vector<std::pair<D,V>> second;
                for(size_t h=i;h<j;h++){
                    auto [a,b]=locate(tiles,D(cand[h]));
                    if(scalar(g0+16*a,x0+16*b)!=(cand[h]>>32))return 3;
                    D z=scalar(g1+16*a,x1+16*b);
                    V id=(V(a)<<32)|D(b);
                    for(auto [zz,prev]:second)if(zz==z){
                        if(two<V(cap)){
                            rec[3*two]=prev;rec[3*two+1]=id;
                            rec[3*two+2]=(cand[h]&0xffffffff00000000ull)|z;
                        }
                        two++;
                    }
                    second.push_back({z,id});
                }
            }
            i=j;
        }
    }
    st[0]=trees;st[1]=one;st[2]=two;st[3]=nonempty;st[4]=maxbin;return 0;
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

with TemporaryDirectory(prefix="ps32-refined-") as tmp:
    path = Path(tmp)
    (path/"b.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(path/"b.cpp"),"-o",str(path/"b.so")],check=True)
    lib = ct.CDLL(str(path/"b.so"))
    ptr = ct.c_void_p
    lib.run.argtypes = [ct.c_int]+[ptr]*3+[ct.c_int]+[ptr]*7+[ct.c_int]
    lib.run.restype = ct.c_int
    lib.check.argtypes = [ptr,ptr,ct.c_int,ptr]
    probe = np.empty(32,dtype=np.uint32)
    rinv = pow(1<<32,-1,P)
    for i,j in [(0,0),(14281,136),(len(enc)-1,len(enc)-32)]:
        lib.check(GG[0][i].ctypes.data,XT.ctypes.data+4*j,XT.shape[1],probe.ctypes.data)
        g = GG[0][i].astype(U)*rinv%P
        assert np.array_equal(probe,XX[0][j:j+32].astype(U)@g%P)
    def run(sh):
        stats = np.empty(5,dtype=U)
        cap = 8
        while True:
            rec = np.empty((cap,3),dtype=U)
            err = lib.run(sh,primary.ctypes.data,secondary.ctypes.data,e.ctypes.data,len(enc),
                          *(x.ctypes.data for x in (XT,XX[0],GG[0],XX[1],GG[1],stats,rec)),cap)
            assert not err,(sh,err)
            n,n1,n2,nfine,maxbin = map(int,stats)
            assert n==sizes[sh]
            if n2<=cap:
                break
            cap = n2
        for x,y,key in rec[:n2]:
            pairs = []
            for ij in (x,y):
                a,b = divmod(int(ij),1<<32)
                vv = [sum(int(g[a,d])*int(z[b,d]) for d in range(16))*rinv%P
                      for g,z in zip(GG,XX)]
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

    total = ties1 = ties2 = fine = largest = 0
    digest = sha256()
    perf = []
    end = FIRST
    with ThreadPoolExecutor(max_workers=2) as pool:
        while end<M:
            if perf and monotonic()-start+max(5,2*max(perf[-8:]))>282:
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
                print("through shard",end-1,"trees",total,"within refined strata ties:",
                      ties1,ties2,"seconds:",round(monotonic()-start,2),flush=True)
    print("B SHARDS [start,end):",(FIRST,end),"verified trees:",total,
          "refined nonempty strata:",fine,"largest:",largest,
          "within-stratum q3, two-point tied pairs:",ties1,ties2,
          "index digest:",digest.hexdigest(),"B suffix remaining:",sum(sizes[end:]),
          "elapsed:",round(monotonic()-start,2),flush=True)
```

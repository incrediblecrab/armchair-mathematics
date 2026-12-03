```python
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np

start = monotonic()
FIRST = 0
P, M = 998244353, 1021
U = np.uint64
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
assert den == (351839196,497497185)

# The two centroid classes cannot collide. At a primitive 16th root,
# a double pole requires two 16-vertex components. There is exactly one
# such edge subset for a bicentroid tree and none for a unicentroid tree.
#
# Further independent shards: for 1<=r<=5, let C_r=sum S_{T[A]} over
# r-sets A with connected complement. At a primitive (32-r)th root zeta,
# (1-q^(32-r))*S_T = (-1)^(31-r)*C_r there. D_r*C_r has degree at most
# r(r-1)/2 < phi(32-r), so equality of S_T forces equality of every C_r.
# Evaluate C_r at q=3 mod M. Let B=1+sum C_r t^r mod t^6 and take a
# fixed linear combination of [t^r]tB'/B, r=1,...,5. This is additive
# across the two central halves since the whole pruning series factors.
weights = (421,593,39,817,159)
assert all((1-pow(3,j,M)) % M for j in range(1,6))

@cache
def children(word):
    depth = v = 0
    kids = []
    for c in bin(word)[3:-1]:
        v = 2*v+int(c)
        depth += 1 if c=="1" else -1
        if depth==0:
            kids.append(v)
            v = 0
    assert depth==0
    return tuple(kids)

def mul(a,b,limit):
    out = [0]*min(limit,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:max(0,len(out)-i)]):
            out[i+j] = (out[i+j]+x*y) % M
    return out

def shard_value(a):
    a = a+[0]*(6-len(a))
    d = [0]
    for i in range(1,6):
        d.append((i*a[i]-sum(d[k]*a[i-k] for k in range(1,i))) % M)
    return sum(x*y for x,y in zip(weights,d[1:])) % M

@cache
def small(word):
    n = word.bit_length()//2
    assert n<=5
    f, branch = [0,1],[1]
    for kid in children(word):
        fk,sk,bk,_ = small(kid)
        f = mul(f,[sk]+[-x for x in fk[1:]],6)
        branch = mul(branch,bk,6)
    s = sum(f[j]*pow(1-pow(3,j,M),-1,M) for j in range(1,len(f))) % M
    whole = branch+[0]*(max(n+1,len(branch))-len(branch))
    whole[n] = (whole[n]+s) % M
    return f,s,whole,(shard_value(whole)-shard_value(branch)) % M

R = [0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,235381]
W = [[0]+[pow((1-pow(q,j,P))%P,-1,P) for j in range(1,33)] for q in (3,9)]
code = [None,np.array([2],dtype=U)]
last = [None,np.zeros(1,dtype=np.int8)]
idx = [None,np.zeros(1,dtype=np.int32)]
corr = [None,np.array([small(2)[3]],dtype=np.int32)]
shard = [None,corr[1].copy()]
F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]
for n in range(2,17):
    code.append(np.empty(R[n],dtype=U))
    last.append(np.empty(R[n],dtype=np.int8))
    idx.append(np.empty(R[n],dtype=np.int32))
    shard.append(np.empty(R[n],dtype=np.int32))
    for f in F:
        f.append(np.empty((R[n],n),dtype=np.uint32))
    pos = 0
    for k in range(1,n):
        t = n-k
        el = np.flatnonzero(last[t]<=k)
        lo = np.where(last[t][el]==k,idx[t][el],0)
        mult = R[k]-lo.astype(np.int64)
        m = int(mult.sum())
        if not m:
            continue
        ii = np.repeat(el,mult)
        jj = np.arange(m)-np.repeat(np.cumsum(mult)-mult-lo,mult)
        for o in range(0,m,4096):
            i,j = ii[o:o+4096],jj[o:o+4096]
            sl = slice(pos,pos+len(i))
            code[n][sl] = (((code[t][i]>>1)<<(2*k))|code[k][j])<<1
            last[n][sl],idx[n][sl] = k,j
            shard[n][sl] = shard[t][i]+shard[k][j]-(corr[t][i] if t<=5 else 0)
            for f,s in zip(F,S):
                x = f[t][i].astype(U)
                h = np.column_stack((s[k][j],P-f[k][j])).astype(U)
                y = np.zeros((len(i),n),dtype=U)
                for d in range(t):
                    y[:,d:d+k+1] += x[:,d,None]*h
                f[n][sl] = y%P
            pos += len(i)
    assert pos==R[n]==np.unique(code[n]).size
    if n<=5:
        corr.append(np.array([small(int(v))[3] for v in code[n]],dtype=np.int32))
        shard[n] += corr[n]
        assert all(int(s)%M==shard_value(small(int(v))[2])
                   for s,v in zip(shard[n],code[n]))
    shard[n] %= M
    for f,s,w in zip(F,S,W):
        s.append((f[n].astype(U)@np.array(w[1:n+1],dtype=U)%P).astype(np.uint32))

order = np.argsort(shard[16],kind="stable")
enc = code[16][order]
freq = np.bincount(shard[16],minlength=M)
ends = np.r_[0,np.cumsum(freq)].astype(np.int32)
def group_pairs(s):
    for a in range(M):
        b = (s-a)%M
        if a<=b and freq[a] and freq[b]:
            yield a,b
sizes = [sum(comb(int(freq[a])+1,2) if a==b else int(freq[a])*int(freq[b])
             for a,b in group_pairs(s)) for s in range(M)]
assert sum(sizes)==27702225271
print("D32:",den,"B shard count, minimum, maximum, total:",
      M,min(sizes),max(sizes),sum(sizes),flush=True)

X,G,refg = [],[],[]
for f,w in zip(F,W):
    x = f[16][order].astype(U)
    k = np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                  for i in range(1,17)],dtype=U)
    g = x@k%P
    X.append(np.ascontiguousarray(x.T,dtype=np.uint32))
    G.append(np.ascontiguousarray((g<<32)%P,dtype=np.uint32))
    refg.append(g[:32].copy())
del x,g,F,S

cpp = r'''
#include <cstdint>
#include <algorithm>
using D=uint32_t; using V=uint64_t;
constexpr D P=998244353, MI=INV;
static inline D red(V s) {
    D m=D(s)*MI;
    V r=(s>>32)+((V(m)*P)>>32)+(D(s)!=0);
    if(r>=4ull*P)r-=4ull*P;
    if(r>=2ull*P)r-=2ull*P;
    if(r>=P)r-=P;
    return D(r);
}
template<bool Find>
static V gen(int sh,const int*end,int mod,const D*x,const D*y,
             const D*g,const D*h,V*out,const V*want,int nw) {
    const int N=end[mod];
    V pos=0;
    for(int a=0;a<mod;a++) {
        int b=sh-a;if(b<0)b+=mod;
        if(b<a)continue;
        for(int i=end[a];i<end[a+1];i++) {
            for(int j=(a==b?i:end[b]);j<end[b+1];j+=32) {
                int len=std::min(32,end[b+1]-j);
                alignas(64) V s[32]={},t[32]={};
                for(int d=0;d<16;d++) {
                    D v=g[16*i+d],w=h[16*i+d];
                    const D *xx=x+d*N+j,*yy=y+d*N+j;
                    if(len==32) {
                        for(int k=0;k<32;k++){
                            s[k]+=V(v)*xx[k];t[k]+=V(w)*yy[k];
                        }
                    } else {
                        for(int k=0;k<len;k++){
                            s[k]+=V(v)*xx[k];t[k]+=V(w)*yy[k];
                        }
                    }
                }
                for(int k=0;k<len;k++) {
                    V key=(V(red(s[k]))<<32)|red(t[k]);
                    if constexpr(!Find) out[pos++]=key;
                    else for(int z=0;z<nw;z++)if(key==want[z]){
                        out[pos++]=(V(i)<<32)|D(j+k);break;
                    }
                }
            }
        }
    }
    return pos;
}
extern "C" V run(int sh,const int*end,int mod,const D*x,const D*y,
                 const D*g,const D*h,V*out,const V*want,int nw) {
    return nw?gen<true>(sh,end,mod,x,y,g,h,out,want,nw)
             :gen<false>(sh,end,mod,x,y,g,h,out,want,nw);
}
extern "C" void stats(const V*x,V n,V*out) {
    V a=0,b=0,c1=0,c2=0,prev=~V(0);
    for(V i=0;i<n;i++) {
        V v=x[i];bool eq1=(v>>32)==(prev>>32),eq2=v==prev;
        c1=eq1?c1+1:0;c2=eq2?c2+1:0;
        a+=c1;b+=c2;prev=v;
    }
    out[0]=a;out[1]=b;
}
'''.replace("=INV","="+str((-pow(P,-1,1<<32))%(1<<32)))

def coeff(pair,w):
    bits = comb(w+31,31).bit_length()+1
    mask = (1<<((w+1)*bits))-1
    @cache
    def conditional(kids):
        row = [1<<(c*bits) for c in range(w+1)]
        for t in kids:
            s,v = conditional(children(t))
            row = [a*(s-b)&mask for a,b in zip(row,v)]
        return sum(row)&mask,row
    val = conditional(children(pair[0])+(pair[1],))[0]
    conditional.cache_clear()
    return [(val>>(i*bits))&((1<<bits)-1) for i in range(w+1)]

with TemporaryDirectory(prefix="ps32-bic-") as tmp:
    path = Path(tmp)
    (path/"b.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(path/"b.cpp"),"-o",str(path/"b.so")],check=True)
    lib = ct.CDLL(str(path/"b.so"))
    ptr = ct.c_void_p
    lib.run.argtypes = [ct.c_int,ptr,ct.c_int]+[ptr]*6+[ct.c_int]
    lib.run.restype = ct.c_uint64
    lib.stats.argtypes = [ptr,ct.c_uint64,ptr]
    lib.stats.restype = None
    status = np.empty(2,dtype=U)
    empty = np.empty(0,dtype=U)
    keys = np.empty(max(sizes),dtype=U)
    def generate(sh,out,want):
        return lib.run(sh,ends.ctypes.data,M,*(a.ctypes.data for a in (*X,*G)),
                       out.ctypes.data,want.ctypes.data,len(want))

    N = n1 = n2 = 0
    digest = sha256()
    perf = []
    for sh in range(FIRST,M):
        if perf and monotonic()-start+max(4,2*max(perf[-8:]))>284:
            break
        tick = monotonic()
        v = keys[:sizes[sh]]
        assert generate(sh,v,empty)==len(v)
        if sh==FIRST:
            a,b = next(group_pairs(sh))
            i = int(ends[a])
            j = i if a==b else int(ends[b])
            h = min(16,int(ends[b+1])-j)
            # Direct Python-integer dot products on actual tree records.
            for off in range(h):
                expect = [sum(int(g[i,d])*int(x[d,j+off]) for d in range(16))%P
                          for g,x in zip(refg,X)]
                assert int(v[off])==(expect[0]<<32)|expect[1]
        v.sort()
        lib.stats(v.ctypes.data,len(v),status.ctypes.data)
        z1,z2 = map(int,status)
        # Bind the shard ID, count, sorted endpoints and both tie counts.
        digest.update(np.array([sh,len(v),v[0],v[-1],z1,z2],dtype="<u8").tobytes())
        if z2:
            wanted,cnt = np.unique(v[1:][v[1:]==v[:-1]],return_counts=True)
            rec = np.empty(sum(map(int,cnt))+len(cnt),dtype=U)
            assert generate(sh,rec,wanted)==len(rec)
            trees = defaultdict(list)
            for ij in rec:
                i,j = divmod(int(ij),1<<32)
                # Re-evaluate without Montgomery arithmetic for the tie certificate.
                vv = [sum(int(x[d,j])*(int(g[i,d])*pow(1<<32,-1,P)%P)
                          for d in range(16))%P for x,g in zip(X,G)]
                key = (vv[0]<<32)|vv[1]
                assert key in wanted
                trees[key].append(tuple(sorted((int(enc[i]),int(enc[j])))))
            assert sum(comb(len(t),2) for t in trees.values())==z2
            for key,ts in trees.items():
                for a,b in combinations(ts,2):
                    assert a!=b
                    for w in (16,32,64,128,256,496):
                        x,y = coeff(a,w),coeff(b,w)
                        d = next((i for i in range(w+1) if x[i]!=y[i]),None)
                        if d is not None:
                            print("DIFFERENT B",sh,divmod(key,1<<32),a,b,
                                  "first weight, counts:",d,x[d],y[d],flush=True)
                            break
                    else:
                        for k in range(1,33):
                            for i in range(496,k-1,-1):
                                x[i] -= x[i-k]
                        print("COUNTEREXAMPLE B",a,b,"numerator ascending:",x,flush=True)
        N += len(v)
        n1 += z1
        n2 += z2
        perf.append(monotonic()-tick)
        if len(perf)==1 or len(perf)%32==0:
            print("through shard",sh,"B trees",N,"within-shard ties",n1,n2,
                  "seconds",round(monotonic()-start,2),flush=True)
    end = FIRST+len(perf)
    assert N==sum(sizes[FIRST:end])
    print("B SHARDS [start,end):",(FIRST,end),"verified trees:",N,
          "q=3, two-point tied pairs within shards:",n1,n2,
          "index digest:",digest.hexdigest(),"B suffix remaining:",sum(sizes[end:]),
          "elapsed:",round(monotonic()-start,2),flush=True)
```

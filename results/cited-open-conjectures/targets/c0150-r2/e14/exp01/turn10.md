```python
from concurrent.futures import ThreadPoolExecutor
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
assert sum(sizes)==27702225271 and sum(sizes[:FIRST])==3748640891
print("D32:",den,"half signature groups:",len(group),"start shard:",FIRST,flush=True)

# Keep all factors as ordinary field representatives, in just one layout.
# Matrix entries are exact uint64 dot products: 16*(P-1)^2 < 2^64.
X,G = [],[]
for f,w in zip(F,W):
    x = np.ascontiguousarray(f[order],dtype=U)
    k = np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                  for i in range(1,17)],dtype=U)
    X.append(x)
    G.append(np.ascontiguousarray(x@k%P))
del F,x
assert 16*(P-1)**2 < 2**64

def tiles(sh):
    for a in range(M):
        b = (sh-a)%M
        if b<a:
            continue
        for i in range(prim[a],prim[a+1]):
            for j in range(i if a==b else prim[b],prim[b+1]):
                yield (int(sec[i])+int(sec[j]))%H,i,j

def numpy_reference(sh,h):
    keys = []
    ids = []
    for s,i,j in tiles(sh):
        if s!=h:
            continue
        lo,hi = int(e[i]),int(e[j])
        l,r = slice(lo,e[i+1]),slice(hi,e[j+1])
        v = (G[0][l]@X[0][r].T)%P
        a,b = (np.triu_indices(len(v)) if i==j else
               np.unravel_index(np.arange(v.size),v.shape))
        keys.append(v[a,b])
        ids.append(((a.astype(U)+lo)<<32)|(b.astype(U)+hi))
    if not keys:
        return 0,[]
    v,ids = np.concatenate(keys),np.concatenate(ids)
    ix = np.argsort(v)
    u = v[ix]
    same = u[1:]==u[:-1]
    repeated = np.r_[False,same] | np.r_[same,False]
    return len(v),sorted((int(x),int(y)) for x,y in zip(u[repeated],ids[ix[repeated]]))

refn,ref = numpy_reference(139,36727)
print("independent failed-bin reference: trees, repeated q3 records, SHA256:",
      refn,len(ref),sha256(np.array(ref,dtype="<u8").tobytes()).hexdigest(),flush=True)

# No native fingerprint arithmetic, diagonal-rank inversion, or ordinal
# reconstruction. NumPy's independently tested ordinary uint64 matmul
# supplies the reference. The native implementation takes the SAME 2-D
# layout, emits explicit IDs for every repeated q3 record, and is checked
# on the entire formerly failing bin. A mismatch selects a complete
# NumPy reference sieve, not a skipped bin or an assumed inequality.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cstring>
using D=uint32_t;using V=uint64_t;
constexpr V P=998244353;
struct Tile {int a,b;};
extern "C" int run(int sh,int only,const int*pr,const int*sec,const int*e,
 const V*x,const V*g,V*stat,V*out,int cap){
    std::vector<std::vector<Tile>> bins(65521);
    for(int a=0;a<1021;a++){
        int b=sh-a;if(b<0)b+=1021;if(a>b)continue;
        for(int i=pr[a];i<pr[a+1];i++)for(int j=(a==b?i:pr[b]);j<pr[b+1];j++){
            int h=sec[i]+sec[j];if(h>=65521)h-=65521;
            if(only<0||only==h)bins[h].push_back({i,j});
        }
    }
    V trees=0,records=0,pairs=0,nonempty=0,maxbin=0;
    std::vector<D> v,table,hits;
    std::vector<V> id;
    for(int h=0;h<65521;h++){
        const auto&t=bins[h];if(t.empty())continue;
        V n=0;
        for(auto[a,b]:t){
            V na=e[a+1]-e[a],nb=e[b+1]-e[b];
            n+=a==b?na*(na+1)/2:na*nb;
        }
        trees+=n;nonempty++;maxbin=std::max(n,maxbin);
        if(n==1)continue;
        if(n>0x3fffffffu)return 1;
        v.resize(n);id.resize(n);D pos=0;
        for(auto[a,b]:t){
            for(int i=e[a];i<e[a+1];i++){
                const V*left=g+16ull*i;
                int j=a==b?i:e[b],stop=e[b+1];
                for(;j+8<=stop;j+=8){
                    V sums[8]={};
                    const V*right=x+16ull*j;
                    for(int k=0;k<8;k++)
                        for(int d=0;d<16;d++)sums[k]+=left[d]*right[16*k+d];
                    for(int k=0;k<8;k++){
                        v[pos]=D(sums[k]%P);id[pos++]=(V(i)<<32)|D(j+k);
                    }
                }
                for(;j<stop;j++){
                    V sum=0;const V*right=x+16ull*j;
                    for(int d=0;d<16;d++)sum+=left[d]*right[d];
                    v[pos]=D(sum%P);id[pos++]=(V(i)<<32)|D(j);
                }
            }
        }
        if(pos!=n)return 2;
        D slots=1;while(slots<2*n)slots*=2;
        table.assign(slots,~D(0));hits.clear();
        // Keep only one table entry per distinct residue. Mark the first
        // occurrence once; emit all later occurrences of that residue.
        for(D i=0;i<n;i++){
            D z=v[i],k=z&(slots-1);
            while(table[k]!=~D(0) && (v[table[k]]&0x7fffffffu)!=z)
                k=(k+1)&(slots-1);
            if(table[k]==~D(0)){table[k]=i;continue;}
            D first=table[k];
            if(!(v[first]>>31)){hits.push_back(first);v[first]|=1u<<31;}
            hits.push_back(i);
        }
        for(D i:hits){
            if(records<V(cap)){
                out[2*records]=(V(h)<<32)|(v[i]&0x7fffffffu);
                out[2*records+1]=id[i];
            }
            records++;
        }
    }
    stat[0]=trees;stat[1]=records;stat[2]=nonempty;stat[3]=maxbin;
    return 0;
}
'''

def exact_coeff(pair,w):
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

def resolve(sh,rows):
    if not len(rows):
        return 0,0
    key,ids = rows.T
    i,j = (ids>>32).astype(np.intp),(ids&0xffffffff).astype(np.intp)
    assert np.all(i<=j) and len(np.unique(ids))==len(ids)
    assert np.all((sig[i,0]+sig[j,0])%M==sh)
    assert np.all((sig[i,1]+sig[j,1])%H==key>>32)
    q3,q9 = ((g[i]*x[j]).sum(axis=1,dtype=U)%P for g,x in zip(G,X))
    assert np.array_equal(q3,key&0xffffffff)
    ix = np.lexsort((q9,key))
    s = key[ix]
    cuts = np.r_[0,np.flatnonzero(s[1:]!=s[:-1])+1,len(s)]
    lengths = np.diff(cuts)
    assert np.all(lengths>=2)
    n1 = int((lengths*(lengths-1)//2).sum())
    n2 = 0
    for a,b in zip(cuts[:-1],cuts[1:]):
        sub = ix[a:b]
        for l,r in combinations(sub,2):
            if q9[l]!=q9[r]:
                continue
            n2 += 1
            A,B = (tuple(sorted((int(enc[i[k]]),int(enc[j[k]])))) for k in (l,r))
            assert A!=B
            for w in (16,32,64,128,256,496):
                v,z = exact_coeff(A,w),exact_coeff(B,w)
                d = next((t for t in range(w+1) if v[t]!=z[t]),None)
                if d is not None:
                    print("DIFFERENT B",sh,(int(q3[l]),int(q9[l])),A,B,
                          "first weight,counts:",d,v[d],z[d],flush=True)
                    break
            else:
                for k in range(1,33):
                    for t in range(496,k-1,-1):
                        v[t]-=v[t-k]
                print("COUNTEREXAMPLE B",A,B,"D32*S ascending:",v,flush=True)
    return n1,n2

# Independent whole-primary implementation: pool (secondary,q3) across
# all coarse rectangles, sort globally, and replay only when there are ties.
# This is also a fallback if any optimized result fails its reference.
bounds = e[prim]
def reference_primary(sh):
    def blocks():
        for a in range(M):
            b = (sh-a)%M
            if a>b:
                continue
            lo,hi = map(int,bounds[a:a+2])
            p,q = map(int,bounds[b:b+2])
            for o in range(lo,hi,128):
                l = slice(o,min(o+128,hi))
                right = max(o,p) if a==b else p
                if right>=q:
                    continue
                r = slice(right,q)
                z = G[0][l]@X[0][r].T%P
                h = (sig[l,1,None]+sig[None,r,1])%H
                v = (h.astype(U)<<32)|z
                if a==b:
                    ii,jj = np.triu_indices(v.shape[0],m=v.shape[1])
                    yield v[ii,jj],(ii+o,jj+right)
                else:
                    yield v,(o,right)
    buf = np.empty(sizes[sh],dtype=U)
    pos = 0
    for v,_ in blocks():
        buf[pos:pos+v.size] = v.ravel()
        pos += v.size
    assert pos==len(buf)
    buf.sort()
    repeat = np.unique(buf[1:][buf[:-1]==buf[1:]])
    del buf
    out = []
    if len(repeat):
        for v,(i,j) in blocks():
            k = np.searchsorted(repeat,v)
            hit = repeat[np.minimum(k,len(repeat)-1)]==v
            if v.ndim==1:
                out.extend(zip(v[hit],(i[hit].astype(U)<<32)|j[hit].astype(U)))
            else:
                y,z = np.nonzero(hit)
                out.extend(zip(v[y,z],((y.astype(U)+i)<<32)|(z.astype(U)+j)))
    return np.array(out,dtype=U).reshape(-1,2)

with TemporaryDirectory(prefix="ps32-exact-") as tmp:
    path = Path(tmp)
    (path/"check.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    native = cc is not None
    if native:
        subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                        str(path/"check.cpp"),"-o",str(path/"check.so")],check=True)
        lib = ct.CDLL(str(path/"check.so"))
        lib.run.argtypes = [ct.c_int]*2+[ct.c_void_p]*7+[ct.c_int]
        lib.run.restype = ct.c_int
    def collect(sh,only=-1):
        cap = 8192
        while True:
            out = np.empty((cap,2),dtype=U)
            st = np.empty(4,dtype=U)
            err = lib.run(sh,only,*(v.ctypes.data for v in (prim,sec,e,X[0],G[0],st,out)),cap)
            if err:
                raise ArithmeticError(("native count error",sh,only,err))
            if int(st[1])<=cap:
                return tuple(map(int,st)),out[:int(st[1])]
            cap = int(st[1])

    if native:
        st,out = collect(139,36727)
        got = sorted((int(v)&0xffffffff,int(i)) for v,i in out)
        native = st[0]==refn and got==ref
        print("formerly failing bin: native agrees on every repeated key AND ID:",native,flush=True)

    # Count shard 139 by an independent complete implementation before
    # proceeding; thus even a further acceleration mismatch loses no work.
    base = reference_primary(139)
    z1,z2 = resolve(139,base)
    if native:
        st,out = collect(139)
        native = (st[0]==sizes[139] and len(out)==len(base) and
                  np.array_equal(out[np.argsort(out[:,1])],base[np.argsort(base[:,1])]))
    print("B shard 139 COMPLETE:",sizes[139],"q3,two-point pairs:",z1,z2,
          "whole-shard native agreement:",native,flush=True)
    total,ties1,ties2,end = sizes[139],z1,z2,140
    digest = sha256(np.array([139,total,z1,z2],dtype="<u8").tobytes())

    def work(sh):
        if native:
            st,rows = collect(sh)
            assert st[0]==sizes[sh]
            try:
                n1,n2 = resolve(sh,rows)
            except AssertionError:
                print("replacing invalid native record set with full NumPy sieve:",sh,flush=True)
                n1,n2 = resolve(sh,reference_primary(sh))
        else:
            n1,n2 = resolve(sh,reference_primary(sh))
        return sh,sizes[sh],n1,n2

    workers = 2 if native else 1
    times = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while end<M:
            if monotonic()-start + (max(8,2*max(times[-8:])) if times else 12)>282:
                break
            tick = monotonic()
            for row in pool.map(work,range(end,min(end+workers,M))):
                sh,n,n1,n2 = row
                total += n
                ties1 += n1
                ties2 += n2
                end = sh+1
                digest.update(np.array(row,dtype="<u8").tobytes())
            times.append(monotonic()-tick)
            if len(times)==1 or len(times)%24==0:
                print("through shard",end-1,"trees",total,"within-bin ties",ties1,ties2,
                      "elapsed",round(monotonic()-start,2),flush=True)
    assert total==sum(sizes[FIRST:end])
    print("B SHARDS [start,end):",(FIRST,end),"verified trees:",total,
          "within-stratum q3,two-point pairs:",ties1,ties2,
          "index digest:",digest.hexdigest(),"B suffix remaining:",sum(sizes[end:]),
          "elapsed:",round(monotonic()-start,2),flush=True)
```

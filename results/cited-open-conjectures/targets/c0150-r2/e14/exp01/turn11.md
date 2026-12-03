```python
from concurrent.futures import ThreadPoolExecutor
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import os
import shutil
import subprocess
import numpy as np

start = monotonic()
P, M, H, FIRST = 998244353, 1021, 65521, 560
U = np.uint64
params = ((3,M,(421,593,39,817,159)), (7,H,(3911,681,503,17011,27827)))
W = [[0]+[pow(1-pow(q,j,P),-1,P) for j in range(1,33)] for q in (3,9)]
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
assert den == (351839196,497497185)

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
def roots():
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
    return code,sig,F,S

code,sig,F,S = roots()
order = np.lexsort((sig[16][:,1],sig[16][:,0]))
enc,sg = code[16][order],sig[16][order]
e = np.r_[0,np.flatnonzero(np.any(sg[:-1]!=sg[1:],axis=1))+1,len(sg)].astype(np.int32)
group = sg[e[:-1]]
prim = np.searchsorted(group[:,0],np.arange(M+1)).astype(np.int32)
sec = group[:,1].copy()
freq = np.bincount(sg[:,0],minlength=M)
sizes = [sum(comb(int(freq[a])+1,2) if a==b else int(freq[a])*int(freq[b])
             for a in range(M) for b in [(s-a)%M] if a<=b) for s in range(M)]
assert sum(sizes)==27702225271 and sum(sizes[FIRST:])==12535965999
print("D32:",den,"B half types, signature groups, remaining:",len(enc),len(group),
      sum(sizes[FIRST:]),flush=True)

# Determine the precise side-table requirements for the remaining class.
def parts(n,k=1):
    if not n:
        yield ()
    for i in range(k,min(15,n)+1):
        for t in parts(n-i,i):
            yield (i,)+t

@cache
def ct(pr):
    return prod(comb(R[k]+m-1,m) for k,m in Counter(pr).items())

L,RHS = set(),set()
npf = check = rectangles = 0
for pr in parts(31):
    m = pr.count(1)
    r = pr[m:]
    a,b = min(((r[:i],r[i:]) for i in range(len(r)+1)),
              key=lambda ab:(max(map(ct,ab)),ct(ab[0])*ct(ab[1]),
                             abs(sum(ab[0])-sum(ab[1]))))
    if sum(a)<sum(b):
        a,b = b,a
    L.add((m,a))
    RHS.add(b)
    npf += 1
    check += ct(pr)
    rectangles += ct(a)*ct(b)
assert npf==6158 and check==82270184950
leftwords = sum(ct(a)*(32-m-sum(a)) for m,a in L)
rightwords = sum(ct(b)*(sum(b)+1) for b in RHS)
sides = RHS|{a for m,a in L}
print("U planning: profiles, valid, before boundary-ID mask:",npf,check,rectangles,
      "distinct sides, total ranks:",len(sides),sum(map(ct,sides)),
      "transformed-left, right uint32 words per point:",leftwords,rightwords,flush=True)

X,G = [],[]
for f,w in zip(F,W):
    x = np.ascontiguousarray(f[16][order],dtype=U)
    k = np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                  for i in range(1,17)],dtype=U)
    X.append(x)
    G.append(np.ascontiguousarray(x@k%P))
del x,F,S
assert 16*(P-1)**2 < 2**64

# Only compare a pair of trees inside a common primary and secondary
# pruning bin, but pool every generating rectangle within that bin.
# Use ordinary 64-bit products as in the verified turn-10 reference.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using D=uint32_t;using V=uint64_t;
struct T{int a,b;};
extern "C" int run(int sh,const int*pr,const int*sec,const int*e,
 const V*x,const V*g,V*stat,V*out,int cap){
    std::vector<std::vector<T>> bins(65521);
    for(int a=0;a<1021;a++){
        int b=sh-a;if(b<0)b+=1021;if(a>b)continue;
        for(int i=pr[a];i<pr[a+1];i++)for(int j=(a==b?i:pr[b]);j<pr[b+1];j++){
            int h=sec[i]+sec[j];if(h>=65521)h-=65521;
            bins[h].push_back({i,j});
        }
    }
    V trees=0,records=0,nonempty=0,maxbin=0;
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
                        v[pos]=D(sums[k]%998244353);id[pos++]=(V(i)<<32)|D(j+k);
                    }
                }
                for(;j<stop;j++){
                    V sum=0;const V*right=x+16ull*j;
                    for(int d=0;d<16;d++)sum+=left[d]*right[d];
                    v[pos]=D(sum%998244353);id[pos++]=(V(i)<<32)|D(j);
                }
            }
        }
        if(pos!=n)return 2;
        D slots=1;while(slots<2*n)slots*=2;
        table.assign(slots,~D(0));hits.clear();
        for(D i=0;i<n;i++){
            D z=v[i],k=z&(slots-1);
            while(table[k]!=~D(0)&&(v[table[k]]&0x7fffffffu)!=z)k=(k+1)&(slots-1);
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
    stat[0]=trees;stat[1]=records;stat[2]=nonempty;stat[3]=maxbin;return 0;
}
'''

def exact(pair,w):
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
    assert np.all((sg[i,0]+sg[j,0])%M==sh)
    assert np.all((sg[i,1]+sg[j,1])%H==key>>32)
    q3,q9 = ((g[i]*x[j]).sum(axis=1,dtype=U)%P for g,x in zip(G,X))
    assert np.array_equal(q3,key&0xffffffff)
    ix = np.lexsort((q9,key))
    s = key[ix]
    cuts = np.r_[0,np.flatnonzero(s[1:]!=s[:-1])+1,len(s)]
    lengths = np.diff(cuts)
    assert np.all(lengths>=2)
    n1 = int((lengths*(lengths-1)//2).sum())
    same = (s[1:]==s[:-1]) & (q9[ix[1:]]==q9[ix[:-1]])
    hits = np.flatnonzero(same)
    n2 = 0
    if len(hits):
        for run in np.split(hits,np.flatnonzero(np.diff(hits)!=1)+1):
            for l,r in combinations(ix[run[0]:run[-1]+2],2):
                n2 += 1
                A,B = (tuple(sorted((int(enc[i[k]]),int(enc[j[k]])))) for k in (l,r))
                assert A!=B
                for w in (16,32,64,128,256,496):
                    a,b = exact(A,w),exact(B,w)
                    d = next((t for t in range(w+1) if a[t]!=b[t]),None)
                    if d is not None:
                        print("DIFFERENT B",sh,(int(q3[l]),int(q9[l])),A,B,
                              "first weight,counts:",d,a[d],b[d],flush=True)
                        break
                else:
                    for k in range(1,33):
                        for t in range(496,k-1,-1):
                            a[t]-=a[t-k]
                    print("COUNTEREXAMPLE B",A,B,"D32*S ascending:",a,flush=True)
    return n1,n2

with TemporaryDirectory(prefix="ps32-b-suffix-") as tmp:
    path = Path(tmp)
    (path/"b.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(path/"b.cpp"),"-o",str(path/"b.so")],check=True)
    lib = C.CDLL(str(path/"b.so"))
    lib.run.argtypes = [C.c_int]+[C.c_void_p]*7+[C.c_int]
    lib.run.restype = C.c_int
    def run(sh):
        cap = 8192
        while True:
            out = np.empty((cap,2),dtype=U)
            st = np.empty(4,dtype=U)
            err = lib.run(sh,*(v.ctypes.data for v in (prim,sec,e,X[0],G[0],st,out)),cap)
            assert not err,(sh,err)
            n,nr,nfine,maxbin = map(int,st)
            assert n==sizes[sh]
            if nr<=cap:
                break
            cap = nr
        n1,n2 = resolve(sh,out[:nr])
        return sh,n,n1,n2,nfine,maxbin

    probe = run(139)
    assert probe[1:4]==(24742860,8450,0)
    n=n1=n2=nfine=maxbin=0
    end = FIRST
    perf = []
    digest = sha256()
    cpus = len(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else (os.cpu_count() or 1)
    workers = min(4,cpus)
    print("verified overlap shard:",probe,"workers:",workers,flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while end<M:
            if perf and monotonic()-start+max(6,2*max(perf[-8:]))>282:
                break
            tick = monotonic()
            for row in pool.map(run,range(end,min(end+workers,M))):
                sh,t,a,b,c,d = row
                n += t
                n1 += a
                n2 += b
                nfine += c
                maxbin = max(maxbin,d)
                digest.update(np.array(row,dtype="<u8").tobytes())
                end = sh+1
            perf.append(monotonic()-tick)
            if len(perf)==1 or len(perf)%24==0:
                print("through",end-1,"trees",n,"q3, both-point ties",n1,n2,
                      "seconds",round(monotonic()-start,2),flush=True)
    assert n==sum(sizes[FIRST:end])
    print("B SHARDS [start,end):",(FIRST,end),"verified:",n,"within-bin ties:",n1,n2,
          "refined nonempty strata:",nfine,"largest:",maxbin,"index digest:",digest.hexdigest(),
          "cumulative B coverage:",sum(sizes[:end]),"B remaining:",sum(sizes[end:]),
          "elapsed:",round(monotonic()-start,2),flush=True)
```

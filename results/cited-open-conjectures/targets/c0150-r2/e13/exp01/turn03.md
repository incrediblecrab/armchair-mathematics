```python
import bisect
import ctypes as ct
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path

import numpy as np

p = 998244353
points = (3, 9)
D = tuple(prod(1 - pow(q, j, p) for j in range(1, 32)) % p for q in points)
assert D == (16468105, 704855173)
print("D31:", D, flush=True)

# Rebuild from scratch: no files from another run are required.
source = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
using U=uint64_t;
using W=uint32_t;
constexpr W p=998244353;
struct Limb { U word; int big,first; W h[2][16]; };
struct Mom { W a[2][31]; };
static Mom initial;
static std::vector<Limb> L[16];
static std::vector<W> col[16];
extern "C" void init(const W *m) {
    for(int t=0;t<2;t++) for(int j=0;j<31;j++) initial.a[t][j]=m[t*31+j];
    Limb leaf{}; leaf.word=2;
    for(int t=0;t<2;t++) { leaf.h[t][0]=m[t*31]; leaf.h[t][1]=p-1; }
    L[1].push_back(leaf);
    for(int n=2;n<=15;n++) {
        for(int k=1;k<n;k++) {
            int rem=n-1-k;
            for(const auto &r:L[rem+1]) {
                if(r.big>k) continue;
                int low=(r.big==k?r.first:0);
                for(int v=low;v<int(L[k].size());v++) {
                    const auto &b=L[k][v]; Limb x{};
                    x.big=k; x.first=v;
                    x.word=(U(1)<<(2*n-1))|(b.word<<(2*rem+1))|
                           (r.word&((U(1)<<(2*rem+1))-1));
                    for(int t=0;t<2;t++) {
                        U c[16]={},s=0;
                        for(int j=0;j<=rem;j++)
                            for(int e=0;e<=k;e++)
                                c[j+e]+=U(p-r.h[t][1+j])*b.h[t][e];
                        for(int j=0;j<n;j++) {
                            W z=c[j]%p;
                            x.h[t][j+1]=z?p-z:0;
                            s+=U(z)*initial.a[t][j];
                        }
                        x.h[t][0]=s%p;
                    }
                    L[n].push_back(x);
                }
            }
        }
        std::sort(L[n].begin(),L[n].end(),[](const auto &a,const auto &b){
            return a.word<b.word;
        });
        for(size_t v=1;v<L[n].size();v++) assert(L[n][v-1].word<L[n][v].word);
    }
    for(int k=1;k<=15;k++) {
        int n=L[k].size();
        col[k].resize(2*(k+1)*n);
        for(int t=0;t<2;t++) for(int j=0;j<=k;j++) for(int v=0;v<n;v++)
            col[k][(t*(k+1)+j)*n+v]=L[k][v].h[t][j];
    }
}
extern "C" int nr(int k) { return L[k].size(); }
extern "C" U word(int k,int v) { return L[k][v].word; }
static U choose(int n,int r) {
    if(r>n) return 0;
    r=std::min(n-r,r);
    U z=1; for(int j=1;j<=r;j++) z=z*(n-r+j)/j;
    return z;
}
struct Search {
    const int *a; int start[30],deg[30]; U pref[31],*out;
    Search(const int *s,int n,U *dst):a(s),out(dst) {
        pref[0]=1;
        for(int i=0;i<n;i++) {
            start[i]=(i && a[i-1]==a[i])?start[i-1]:i;
            deg[i]=(i?deg[i-1]:0)+a[i];
            int h=i-start[i]+1;
            pref[i+1]=pref[start[i]]*choose(int(L[a[i]].size())+h-1,h);
        }
    }
    template<int T> void leaves(int lo,int hi,const Mom &m) {
        int k=a[0],n=L[k].size();
        for(int v=lo;v<hi;v+=128) {
            alignas(64) U acc[T][128]={};
            int len=std::min(hi-v,128);
            for(int t=0;t<T;t++) for(int j=0;j<=k;j++) {
                const W* b=col[k].data()+(t*(k+1)+j)*n+v;
                U c=m.a[t][j];
                for(int e=0;e<len;e++) acc[t][e]+=c*b[e];
            }
            // (k+1)*(p-1)^2 < 2^64, including k=15.
            for(int e=0;e<len;e++) {
                if constexpr(T==1) *out++=acc[0][e]%p;
                else *out++=((acc[0][e]%p)<<30)|(acc[1][e]%p);
            }
        }
    }
    template<int T> void walk(int i,int lower,U left,U right,const Mom &m) {
        if(i==0) { leaves<T>(lower+int(left),lower+int(right),m); return; }
        int k=a[i],n=L[k].size(),g=start[i],h=i-g+1;
        U pre=pref[g],all=pre*choose(n-lower+h-1,h);
        assert(left<right && right<=all);
        auto skip=[&](int v){return all-pre*choose(n-v+h-1,h);};
        int v=lower;
        if(left) {
            if(h==1) v+=int(left/pre);
            else for(int end=n;v+1<end;) {
                int mid=(v+end)/2;
                if(skip(mid)<=left) v=mid; else end=mid;
            }
        }
        U at=skip(v);
        for(;at<right;v++) {
            assert(v<n);
            U next=at+pre*choose(n-v+h-2,h-1);
            Mom child;
            for(int t=0;t<T;t++) for(int j=0;j<=deg[i-1];j++) {
                U z=0;
                for(int e=0;e<=k;e++) z+=U(L[k][v].h[t][e])*m.a[t][j+e];
                child.a[t][j]=z%p;
            }
            walk<T>(i-1,a[i-1]==k?v:0,std::max(left,at)-at,std::min(right,next)-at,child);
            at=next;
        }
    }
};
extern "C" void block(const int *a,int n,U lo,U hi,int t,U *out) {
    Search s(a,n,out);
    assert(lo<hi && hi<=s.pref[n] && s.deg[n-1]==30);
    if(t==1) s.walk<1>(n-1,0,lo,hi,initial);
    else s.walk<2>(n-1,0,lo,hi,initial);
    assert(s.out==out+(hi-lo));
}
extern "C" void scatter(const U *x,int n,U *y,int *pos) {
    int cnt[128]={};
    for(int j=0;j<n;j++) ++cnt[x[j]>>53];
    pos[0]=0;
    for(int b=0;b<128;b++) pos[b+1]=pos[b]+cnt[b];
    std::copy(pos,pos+128,cnt);
    for(int j=0;j<n;j++) y[cnt[x[j]>>53]++]=x[j];
}
extern "C" U firstpairs(const U *x,int n) {
    U prev=~U(0),reps=0,out=0;
    for(int i=0;i<n;i++) {
        U v=x[i]>>30;
        if(v!=prev) {prev=v;reps=0;}
        out+=reps++;
    }
    return out;
}
"""

def profiles(n, k):
    if not n:
        yield ()
    for v in range(min(n, k), 0, -1):
        for r in profiles(n-v, v):
            yield (v,) + r

P = list(profiles(30, 15))
A = [np.array(a, np.int32) for a in P]
M = np.array([[pow(1-pow(q, j, p), -1, p) for j in range(1, 32)]
              for q in points], np.uint32)

with tempfile.TemporaryDirectory(prefix="ps31-") as tmp:
    path = Path(tmp)
    compiler = shutil.which("c++")
    assert compiler, "C++17 compiler required"
    subprocess.run([compiler, "-O3", "-march=native", "-std=c++17", "-shared", "-fPIC",
                    "-x", "c++", "-", "-o", str(path/"eval.so")],
                   input=source, text=True, check=True)
    lib = ct.CDLL(str(path/"eval.so"))
    ptr, ci, cu = ct.c_void_p, ct.c_int, ct.c_uint64
    for name, args, rest in (("init", [ptr], None), ("nr", [ci], ci),
                             ("word", [ci, ci], cu), ("block", [ptr,ci,cu,cu,ci,ptr], None),
                             ("scatter", [ptr,ci,ptr,ptr], None), ("firstpairs", [ptr,ci], cu)):
        f = getattr(lib, name)
        f.argtypes, f.restype = args, rest
    lib.init(M.ctypes.data)
    nr = [0] + [lib.nr(k) for k in range(1,16)]
    def count(a):
        return prod(comb(nr[k]+v-1, v) for k,v in Counter(a).items())
    sizes = [count(a) for a in P]
    assert len(P) == 5096 and sum(sizes) == 40330829030
    def block(i, lo, hi, t=2, dst=None):
        if dst is None:
            dst = np.empty(hi-lo, np.uint64)
        assert 0 <= lo < hi <= sizes[i] and len(dst) == hi-lo and dst.flags.c_contiguous
        lib.block(A[i].ctypes.data, len(P[i]), lo, hi, t, dst.ctypes.data)
        return dst
    def limbs(i, rank):
        a = P[i]
        ids = [0]*len(a)
        for j in reversed(range(len(a))):
            k = a[j]
            lower = ids[j+1] if j+1 < len(a) and a[j+1] == k else 0
            g = j
            while g and a[g-1] == k:
                g -= 1
            h, pre = j-g+1, count(a[:g])
            all_ = pre*comb(nr[k]-lower+h-1,h)
            def skip(v):
                return all_ - pre*comb(nr[k]-v+h-1,h)
            l,r = lower,nr[k]
            while l+1<r:
                mid=(l+r)//2
                if skip(mid)<=rank:
                    l=mid
                else:
                    r=mid
            rank -= skip(l)
            ids[j] = l
        assert rank == 0
        return tuple(lib.word(k,v) for k,v in zip(a,ids))
    def children(words):
        root = [[]]
        for word in words:
            stack = [0]
            for b in bin(word)[2:]:
                if b == "1":
                    root[stack[-1]].append(len(root))
                    stack.append(len(root))
                    root.append([])
                else:
                    stack.pop()
            assert stack == [0]
        assert len(root) == 31
        return root
    def reference(words):
        graph = children(words)
        key = 0
        for t in (0,1):
            H = {}
            for v in reversed(range(31)):
                f = [0,1]
                for u in graph[v]:
                    h = H[u]
                    z = [0]*(len(f)+len(h)-1)
                    for j,b in enumerate(h):
                        for e,c in enumerate(f):
                            z[j+e] += b*c
                    f = [x%p for x in z]
                s = sum(int(M[t,j-1])*f[j] for j in range(1,len(f)))%p
                H[v] = [s]+[(-x)%p for x in f[1:]]
            key = (key<<30)|s
        return key

    pilot_n = [min(1024,nr[a[0]]) for a in P]
    pilot = np.concatenate([block(i,0,n) for i,n in enumerate(pilot_n)])
    pilot.sort()
    assert len(pilot)==2212299 and np.all(pilot[1:]!=pilot[:-1])
    assert lib.firstpairs(pilot.ctypes.data,len(pilot))==2404
    del pilot
    rng=np.random.default_rng(31211)
    for i in [0,len(P)-1]+list(map(int,rng.integers(len(P),size=64))):
        x=int(rng.integers(sizes[i]))
        assert int(block(i,x,x+1)[0])==reference(limbs(i,x))
    print("Regenerated pilot: 2,212,299 distinct joint keys; 2,404 first-point pairs.",
          flush=True)

    for a in ((15,15),(10,10,10)):
        i=P.index(a)
        n=min(1<<22,sizes[i])
        for t in (1,2):
            start=time.monotonic()
            z=block(i,sizes[i]-n,sizes[i],t)
            sec=time.monotonic()-start
            assert int(z[-1])==(reference(limbs(i,sizes[i]-1)) >> (30 if t==1 else 0))
            print("benchmark",a,"points",t,"Mtrees/sec",round(n/(1e6*sec),2),flush=True)
            del z

    # Compare one deterministic prefix per profile, globally. Limit temporary
    # storage to at most 1/16 of available space and at most 2.6 GB.
    allowance=min(2_600_000_000,shutil.disk_usage(tmp).free//16)
    divisor=128
    while True:
        ends=[max(n,(s+divisor-1)//divisor) for n,s in zip(pilot_n,sizes)]
        if sum(ends)*8<=allowance:
            break
        if ends==pilot_n:
            raise RuntimeError("Insufficient temporary storage for pilot")
        divisor*=2
    expected=sum(ends)
    print("prefix divisor:",divisor,"classes:",expected,
          "complete profiles:",sum(x==s for x,s in zip(ends,sizes)),flush=True)
    cap=1<<20
    buf=np.empty(cap,np.uint64)
    scattered=np.empty_like(buf)
    pos=np.empty(129,np.int32)
    files=[open(path/str(b),"wb") for b in range(128)]
    def flush(n):
        lib.scatter(buf.ctypes.data,n,scattered.ctypes.data,pos.ctypes.data)
        for b in range(128):
            if pos[b+1]>pos[b]:
                files[b].write(memoryview(scattered[pos[b]:pos[b+1]]))
    start=time.monotonic()
    fill=0
    try:
        for i,end in enumerate(ends):
            lo=0
            while lo<end:
                n=min(end-lo,cap-fill)
                block(i,lo,lo+n,dst=buf[fill:fill+n])
                fill+=n
                lo+=n
                if fill==cap:
                    flush(fill)
                    fill=0
        if fill:
            flush(fill)
    finally:
        for f in files:
            f.close()
    print("generation and bucketing seconds:",round(time.monotonic()-start,2),flush=True)
    total=first=0
    ties=Counter()
    for b in range(128):
        f=path/str(b)
        z=np.fromfile(f,np.uint64)
        f.unlink()
        z.sort()
        total+=len(z)
        first+=lib.firstpairs(z.ctypes.data,len(z))
        for x in z[1:][z[1:]==z[:-1]]:
            ties[int(x)]+=1
    assert total==expected
    print("globally compared:",total,"q3 tied unordered pairs:",first,
          "distinct joint keys:",total-sum(ties.values()),
          "joint tied unordered pairs:",sum(v*(v+1)//2 for v in ties.values()),
          flush=True)

    def coefficients(words,w):
        # Kronecker substitution: each coefficient counts at most all weak
        # compositions of w into 31 parts, so the binary digits cannot carry.
        graph=children(words)
        bits=comb(w+30,30).bit_length()
        mask=(1<<(bits*(w+1)))-1
        tables={}
        for v in reversed(range(31)):
            row=[1<<(bits*c) for c in range(w+1)]
            for u in graph[v]:
                child=tables.pop(u)
                s=sum(child)
                row=[(x*(s-y))&mask for x,y in zip(row,child)]
            tables[v]=row
        s=sum(tables[0])
        return [(s>>(bits*j))&((1<<bits)-1) for j in range(w+1)]

    if ties:
        found={x:[] for x in ties}
        for i,end in enumerate(ends):
            for lo in range(0,end,cap):
                z=block(i,lo,min(lo+cap,end))
                for x in found:
                    found[x].extend((i,lo+int(j)) for j in np.flatnonzero(z==x))
        from itertools import combinations
        for key,ids in found.items():
            assert len(ids)==ties[key]+1
            for u,v in combinations(ids,2):
                U,V=limbs(*u),limbs(*v)
                assert U!=V and reference(U)==reference(V)==key
                for w in (16,32,64,128,256,465):
                    x,y=coefficients(U,w),coefficients(V,w)
                    j=next((j for j in range(w+1) if x[j]!=y[j]),None)
                    if j is not None:
                        print("rejected joint tie:",(key>>30,key%2**30),U,V,
                              "first difference:",j,x[j],y[j],flush=True)
                        break
                else:
                    num=x[:]
                    for d in range(1,32):
                        for j in range(465,d-1,-1):
                            num[j]-=num[j-d]
                    print("COUNTEREXAMPLE centroid limb words:",U,V,
                          "common numerator coefficients ascending:",num,flush=True)
```

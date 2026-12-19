```python
SHARD = 0
# BEGIN RUNNER
import ctypes as ct
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import comb, prod
from pathlib import Path
import numpy as np

p = 998244353
low, high = p*SHARD//12, p*(SHARD+1)//12
D = tuple(prod(1-pow(q,j,p) for j in range(1,32)) % p for q in (3,9))
assert D == (16468105,704855173) and 0 <= SHARD < 12 and sys.byteorder == "little"
print("D31",D,"shard",SHARD,"q3 interval",[low,high],flush=True)

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <unistd.h>
#include <vector>
using U=uint64_t; using W=uint32_t;
constexpr W p=998244353;
struct Limb { U word; int big,first; W h[2][16]; };
struct Mom { W a[2][31]; };
static Mom M;
static std::vector<Limb> L[16];
static std::vector<W> col[16];
extern "C" void init(const W *m) {
    memcpy(M.a,m,sizeof(M.a));
    Limb leaf{}; leaf.word=2;
    for(int t=0;t<2;t++){leaf.h[t][0]=m[31*t];leaf.h[t][1]=p-1;}
    L[1].push_back(leaf);
    for(int n=2;n<=15;n++){
        for(int k=1;k<n;k++){
            int d=n-1-k;
            for(const auto &r:L[d+1]){
                if(r.big>k) continue;
                for(int v=(r.big==k?r.first:0);v<int(L[k].size());v++){
                    const auto &b=L[k][v]; Limb x{};
                    x.big=k; x.first=v;
                    x.word=(U(1)<<(2*n-1))|(b.word<<(2*d+1))|
                           (r.word&((U(1)<<(2*d+1))-1));
                    for(int t=0;t<2;t++){
                        U c[16]={},s=0;
                        for(int j=0;j<=d;j++) for(int e=0;e<=k;e++)
                            c[j+e]+=U(p-r.h[t][j+1])*b.h[t][e];
                        for(int j=0;j<n;j++){
                            W z=c[j]%p; x.h[t][j+1]=z?p-z:0;
                            s+=U(z)*M.a[t][j];
                        }
                        x.h[t][0]=s%p;
                    }
                    L[n].push_back(x);
                }
            }
        }
        std::sort(L[n].begin(),L[n].end(),[](const auto &a,const auto &b){return a.word<b.word;});
        for(size_t v=1;v<L[n].size();v++)assert(L[n][v-1].word<L[n][v].word);
    }
    for(int k=1;k<=15;k++){
        int n=L[k].size(); col[k].resize((k+1)*n);
        for(int j=0;j<=k;j++)for(int v=0;v<n;v++)col[k][j*n+v]=L[k][v].h[0][j];
    }
}
extern "C" int nr(int k){return L[k].size();}
extern "C" U word(int k,int v){return L[k][v].word;}
static U C(int n,int r){
    if(n<r)return 0;
    r=std::min(n-r,r);
    U z=1;for(int j=1;j<=r;j++)z=z*(n-r+j)/j;
    return z;
}
struct Search{
    const int *a; int start[30],deg[30]; U pref[31],*out; W low,width;
    Search(const int *s,int n,U *dst,W l,W h):a(s),out(dst),low(l),width(h-l){
        pref[0]=1;
        for(int i=0;i<n;i++){
            int k=a[i];
            start[i]=(i && a[i-1]==k)?start[i-1]:i;
            deg[i]=(i?deg[i-1]:0)+k;
            int h=i-start[i]+1;
            pref[i+1]=pref[start[i]]*C(int(L[k].size())+h-1,h);
        }
    }
    void leaves(int lo,int hi,const Mom &m){
        int k=a[0],n=L[k].size();
        for(int v=lo;v<hi;v+=256){
            alignas(64) U z[256]={};alignas(64) W val[256];int ids[256],nh=0;
            int len=std::min(hi-v,256);
            for(int j=0;j<=k;j++){
                const W* b=col[k].data()+j*n+v;U c=m.a[0][j];
                for(int e=0;e<len;e++)z[e]+=c*b[e];
            }
            for(int e=0;e<len;e++)val[e]=z[e]%p;
            for(int e=0;e<len;e++){ids[nh]=e;nh+=W(val[e]-low)<width;}
            for(int u=0;u<nh;u++){
                int e=ids[u];const W *b=L[k][v+e].h[1];U s=0;
                for(int j=0;j<=k;j++)s+=U(b[j])*m.a[1][j];
                *out++=(U(val[e])<<30)|(s%p);
            }
        }
    }
    void walk(int i,int lower,U left,U right,const Mom &m){
        if(!i){leaves(lower+int(left),lower+int(right),m);return;}
        int k=a[i],n=L[k].size(),g=start[i],h=i-g+1;
        U pre=pref[g],all=pre*C(n-lower+h-1,h);
        assert(left<right && right<=all);
        auto skip=[&](int v){return all-pre*C(n-v+h-1,h);};
        int v=lower;
        if(left){
            if(h==1)v+=left/pre;
            else for(int end=n;v+1<end;){
                int mid=(v+end)/2;if(skip(mid)<=left)v=mid;else end=mid;
            }
        }
        U at=skip(v);
        for(;at<right;v++){
            assert(v<n);
            U next=at+pre*C(n-v+h-2,h-1);Mom child;
            for(int t=0;t<2;t++)for(int j=0;j<=deg[i-1];j++){
                U s=0;
                for(int e=0;e<=k;e++)s+=U(L[k][v].h[t][e])*m.a[t][j+e];
                child.a[t][j]=s%p;
            }
            walk(i-1,a[i-1]==k?v:0,std::max(left,at)-at,std::min(right,next)-at,child);
            at=next;
        }
    }
};
extern "C" int block(const int *a,int n,U lo,U hi,W l,W h,U *dst){
    Search s(a,n,dst,l,h);assert(lo<hi && hi<=s.pref[n] && s.deg[n-1]==30);
    s.walk(n-1,0,lo,hi,M);return s.out-dst;
}
struct __attribute__((packed)) Six { W l; uint16_t h; };
static_assert(sizeof(Six)==6);
struct Bucket{int fd,used;W count;Six buf[8192];};
static std::vector<Bucket> bk;
static bool flush(Bucket &b){
    const char *s=(const char*)b.buf;int n=6*b.used;
    while(n){ssize_t w=write(b.fd,s,n);if(w<=0)return false;s+=w;n-=w;}
    b.used=0;return true;
}
extern "C" void buckets(int n,const int *fds){
    bk.resize(n);for(int b=0;b<n;b++)bk[b].fd=fds[b];
}
extern "C" int put(const U *x,int n,W low,W *counts){
    for(int j=0;j<n;j++){
        W d=W(x[j]>>30)-low;auto &b=bk.at(d>>18);
        U key=(U(d&262143)<<30)|(x[j]&((1u<<30)-1));
        b.buf[b.used++]={W(key),uint16_t(key>>32)};
        b.count++;if(b.used==8192 && !flush(b))return -1;
    }
    for(size_t i=0;i<bk.size();i++)counts[i]=bk[i].count;
    return 0;
}
extern "C" int finish(){for(auto &b:bk)if(!flush(b))return -1;return 0;}

// Group by eight more first-residue bits. Each small group now admits a
// cache-resident table. Hashing chooses slots; full 48-bit keys decide ties.
extern "C" int inspect(const Six *raw,int n,U *first,U *hits,int capacity){
    W cnt[256]={},off[257]={},pos[256],fill[256]={};
    alignas(64) U small[256][16];
    for(int i=0;i<n;i++)cnt[raw[i].h>>8]++;
    for(int g=0;g<256;g++)off[g+1]=off[g]+cnt[g];
    memcpy(pos,off,sizeof(pos));
    std::vector<U> arr(n);
    for(int i=0;i<n;i++){
        unsigned g=raw[i].h>>8,u=fill[g];
        small[g][u]=(U(raw[i].h)<<32)|raw[i].l;
        if(++u==16){memcpy(arr.data()+pos[g],small[g],128);pos[g]+=16;u=0;}
        fill[g]=u;
    }
    for(int g=0;g<256;g++)if(fill[g])memcpy(arr.data()+pos[g],small[g],fill[g]*8);
    int nh=0;U pairs=0;std::vector<U> seen;
    for(int g=0;g<256;g++){
        W hist[1024]={};size_t cap=2;
        while(cap<cnt[g]+cnt[g]/2+1)cap*=2;
        seen.assign(cap,0);size_t mask=cap-1;
        for(W j=off[g];j<off[g+1];j++){
            U key=arr[j],tag=key+1;
            pairs+=hist[(key>>30)&1023]++;
            size_t h=key&mask;
            while(seen[h] && seen[h]!=tag)h=(h+1)&mask;
            if(seen[h]){
                if(nh<capacity)hits[nh]=key;
                nh++;
            }else seen[h]=tag;
        }
    }
    *first=pairs;return nh;
}
"""

def profiles(n,k):
    if not n:
        yield ()
    for v in range(min(n,k),0,-1):
        for r in profiles(n-v,v):
            yield (v,)+r

def children(words):
    g=[[]]
    for w in words:
        stack=[0]
        for c in bin(w)[2:]:
            if c=="1":
                g[stack[-1]].append(len(g))
                stack.append(len(g))
                g.append([])
            else:
                stack.pop()
        assert stack==[0]
    assert len(g)==31
    return g

def coefficients(words,w):
    bits=comb(w+30,30).bit_length()
    mask=(1<<(bits*(w+1)))-1
    g=children(words)
    rows={}
    for v in reversed(range(31)):
        row=[1<<(bits*c) for c in range(w+1)]
        for u in g[v]:
            child=rows.pop(u)
            s=sum(child)
            row=[(x*(s-y))&mask for x,y in zip(row,child)]
        rows[v]=row
    s=sum(rows[0])
    return [(s>>(bits*j))&((1<<bits)-1) for j in range(w+1)]

def ordered_parallel(fn,items):
    with ThreadPoolExecutor(max_workers=2) as pool:
        pending=deque()
        for item in items:
            pending.append(pool.submit(fn,item))
            if len(pending)==3:
                yield pending.popleft().result()
        while pending:
            yield pending.popleft().result()

def main():
    clock=time.monotonic()
    P=list(profiles(30,15))
    A=[np.array(a,np.int32) for a in P]
    M=np.array([[pow(1-pow(q,j,p),-1,p) for j in range(1,32)] for q in (3,9)],np.uint32)
    with tempfile.TemporaryDirectory(prefix="ps31-") as tmp:
        limit=min(21_000_000_000,shutil.disk_usage(tmp).free//4)
        assert limit>=20_250_000_000,("not enough temporary space within budget",limit)
        so=Path(tmp)/"s.so"
        subprocess.run(["c++","-O3","-march=native","-std=c++17","-shared","-fPIC","-x","c++","-","-o",str(so)],input=src,text=True,check=True)
        lib=ct.CDLL(str(so))
        ptr,I,U,W=ct.c_void_p,ct.c_int,ct.c_uint64,ct.c_uint32
        for name,args,ret in [("init",[ptr],None),("nr",[I],I),("word",[I,I],U),
                              ("block",[ptr,I,U,U,W,W,ptr],I),("buckets",[I,ptr],None),
                              ("put",[ptr,I,W,ptr],I),("finish",[],I),
                              ("inspect",[ptr,I,ptr,ptr,I],I)]:
            f=getattr(lib,name)
            f.argtypes,f.restype=args,ret
        lib.init(M.ctypes.data)
        nr=[0]+[lib.nr(k) for k in range(1,16)]
        def count(a):
            return prod(comb(nr[k]+v-1,v) for k,v in Counter(a).items())
        sizes=[count(a) for a in P]
        assert len(P)==5096 and sum(sizes)==40330829030
        def limbs(i,x):
            a=P[i];ids=[0]*len(a)
            for j in reversed(range(len(a))):
                k=a[j];lo=ids[j+1] if j+1<len(a) and a[j+1]==k else 0
                g=j
                while g and a[g-1]==k:g-=1
                h=j-g+1;pre=count(a[:g]);total=pre*comb(nr[k]-lo+h-1,h)
                def skip(v):return total-pre*comb(nr[k]-v+h-1,h)
                end=nr[k]
                while lo+1<end:
                    mid=(lo+end)//2
                    if skip(mid)<=x:lo=mid
                    else:end=mid
                x-=skip(lo);ids[j]=lo
            assert x==0
            return tuple(lib.word(k,v) for k,v in zip(a,ids))
        def evaluate(task,l=low,h=high):
            i,a,b=task
            z=np.empty(b-a,np.uint64)
            n=lib.block(A[i].ctypes.data,len(P[i]),a,b,l,h,z.ctypes.data)
            assert 0<=n<=len(z)
            return z[:n]
        star=int(evaluate((len(P)-1,0,1),0,p)[0])
        assert (star>>30,star%2**30)==(241147869,656778676)
        test=(0,12340000,12345000)
        q=evaluate(test,0,p)
        assert np.array_equal(evaluate(test),q[((q>>30)>=low)&((q>>30)<high)])

        dtype=np.dtype([("lo","<u4"),("hi","<u2")])
        def inspect(raw):
            hits=np.empty(16,np.uint64);first=np.empty(1,np.uint64)
            while True:
                nh=lib.inspect(raw.ctypes.data,len(raw),first.ctypes.data,hits.ctypes.data,len(hits))
                if nh<=len(hits):return int(first[0]),hits[:nh]
                hits=np.empty(nh,np.uint64)
        rng=np.random.default_rng(31211)
        x=rng.integers(0,1<<48,size=100000,dtype=np.uint64)
        x=np.concatenate((x,x[::7],x[::183],[np.uint64(0)]*3))
        raw=np.empty(len(x),dtype)
        raw["lo"]=x;raw["hi"]=x>>32
        f,h=inspect(raw)
        s=np.sort(x)
        _,c=np.unique(x>>30,return_counts=True)
        assert f==int((c*(c-1)//2).sum()) and np.array_equal(np.sort(h),s[1:][s[1:]==s[:-1]])

        cap=1<<21
        tasks=[(i,x,min(x+cap,n)) for i,n in enumerate(sizes) for x in range(0,n,cap)]
        nb=(high-low+262143)//262144
        files=[tempfile.TemporaryFile(dir=tmp) for _ in range(nb)]
        fd=np.array([f.fileno() for f in files],np.int32)
        lib.buckets(nb,fd.ctypes.data)
        stops=np.empty((len(tasks),nb),np.uint32)
        tested=kept=0
        for ix,z in enumerate(ordered_parallel(evaluate,tasks)):
            i,a,b=tasks[ix];tested+=b-a;kept+=len(z)
            assert 6*kept<=limit
            if lib.put(z.ctypes.data,len(z),low,stops[ix].ctypes.data)!=0:
                raise OSError("bucket write failed")
        assert lib.finish()==0 and tested==sum(sizes) and sum(map(int,stops[-1]))==kept
        del z
        print("all classes enumerated:",tested,"retained:",kept,"seconds:",round(time.monotonic()-clock,2),flush=True)

        def audit_bucket(b):
            f=files[b];f.seek(0)
            raw=np.fromfile(f,dtype)
            f.close()
            assert len(raw)==int(stops[-1,b])
            first,hits=inspect(raw)
            found={}
            for val in np.unique(hits):
                u=int(val)
                pos=np.flatnonzero((raw["hi"]==(u>>32)) & (raw["lo"]==(u&0xffffffff)))
                assert len(pos)==1+np.count_nonzero(hits==val)
                key=((low+(b<<18)+(u>>30))<<30)|(u%2**30)
                blocks=stops[:,b].searchsorted(pos,side="right")
                found[key]=(len(pos),set(map(int,blocks)))
            return len(raw),first,found

        rejected=Counter();last=None;equal=0
        total=pair1=tied=0
        for b,(n,f,hits) in enumerate(ordered_parallel(audit_bucket,range(nb))):
            total+=n;pair1+=f
            for key,(expected,blocks) in sorted(hits.items()):
                ids=[]
                for ix in blocks:
                    i,a,_=tasks[ix]
                    z=evaluate(tasks[ix],0,p)
                    ids.extend((i,a+int(j)) for j in np.flatnonzero(z==key))
                assert len(ids)==expected
                tied+=comb(expected,2)
                for u,v in combinations(sorted(ids),2):
                    U1,V1=limbs(*u),limbs(*v)
                    assert U1!=V1
                    for w in (16,32,64,128,256,465):
                        x,y=coefficients(U1,w),coefficients(V1,w)
                        d=next((d for d in range(w+1) if x[d]!=y[d]),None)
                        if d is not None:
                            rejected[d]+=1
                            rec=(d,key>>30,key%2**30,U1,V1,x[d],y[d])
                            if last is None or rec>last:last=rec
                            break
                    else:
                        num=x[:]
                        for k in range(1,32):
                            for d in range(465,k-1,-1):num[d]-=num[d-k]
                        print("COUNTEREXAMPLE:",U1,V1,"numerator ascending:",num,flush=True)
                        equal+=1
            if (b+1)%64==0 or b+1==nb:
                print("audited interval:",(low,min(high,low+((b+1)<<18))),
                      "classes",total,"first pairs",pair1,"joint pairs",tied,
                      "rejections",sorted(rejected.items()),"equal",equal,
                      "seconds",round(time.monotonic()-clock,2),flush=True)
        assert total==kept and tied==sum(rejected.values())+equal
        print("SHARD RESULT",SHARD,(low,high),total,pair1,tied,sorted(rejected.items()),
              "equal",equal,"last rejection",last,flush=True)

main()
```

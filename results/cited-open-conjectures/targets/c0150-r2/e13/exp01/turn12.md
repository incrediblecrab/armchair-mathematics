```python
import ctypes as ct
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

clock = time.monotonic()
p = 998244353
D = tuple(prod(1-pow(q,j,p) for j in range(1,32)) % p for q in (3,9))
assert D == (16468105,704855173) and sys.byteorder == "little"
print("D31:", D, flush=True)

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <unistd.h>
#include <vector>
using U=uint64_t; using W=uint32_t;
constexpr W P=998244353;
struct Limb{U word;int big,first;W h[2][16];};
struct Mom{W a[2][31];};
static Mom M;
static std::vector<Limb> L[16];
static std::vector<W> col[16];
extern "C" void init(const W *m){
 memcpy(M.a,m,sizeof(M.a));Limb leaf{};leaf.word=2;
 for(int t=0;t<2;t++){leaf.h[t][0]=m[31*t];leaf.h[t][1]=P-1;}
 L[1].push_back(leaf);
 for(int n=2;n<=15;n++){
  for(int k=1;k<n;k++){int d=n-1-k;
   for(const auto &r:L[d+1])if(r.big<=k){
    for(int v=(r.big==k?r.first:0);v<int(L[k].size());v++){
     const auto &b=L[k][v];Limb x{};x.big=k;x.first=v;
     x.word=(U(1)<<(2*n-1))|(b.word<<(2*d+1))|(r.word&((U(1)<<(2*d+1))-1));
     for(int t=0;t<2;t++){U c[16]={},s=0;
      for(int j=0;j<=d;j++)for(int e=0;e<=k;e++)c[j+e]+=U(P-r.h[t][j+1])*b.h[t][e];
      for(int j=0;j<n;j++){W z=c[j]%P;x.h[t][j+1]=z?P-z:0;s+=U(z)*M.a[t][j];}
      x.h[t][0]=s%P;
     }
     L[n].push_back(x);
    }
   }
  }
  std::sort(L[n].begin(),L[n].end(),[](const auto &x,const auto &y){return x.word<y.word;});
  for(size_t v=1;v<L[n].size();v++)assert(L[n][v-1].word<L[n][v].word);
 }
 for(int k=1;k<=15;k++){int n=L[k].size();col[k].resize((k+1)*n);
  for(int j=0;j<=k;j++)for(int v=0;v<n;v++)col[k][j*n+v]=L[k][v].h[0][j];
 }
}
extern "C" int nr(int k){return L[k].size();}
extern "C" U word(int k,int i){return L[k][i].word;}
static U C(int n,int r){if(n<r)return 0;r=std::min(n-r,r);
 U z=1;for(int j=1;j<=r;j++)z=z*(n-r+j)/j;return z;}
struct Search{
 const int *a;int start[30],deg[30];U pre[31],*out,scanned=0;W low,width;int target;
 Search(const int *s,int n,U *dst,W l,W h,int t):a(s),out(dst),low(l),width(h-l),target(t){
  pre[0]=1;for(int i=0;i<n;i++){int k=a[i];
   start[i]=(i&&a[i-1]==k)?start[i-1]:i;deg[i]=(i?deg[i-1]:0)+k;
   int h=i-start[i]+1;pre[i+1]=pre[start[i]]*C(int(L[k].size())+h-1,h);
  }
 }
 void leaves(int lo,int hi,const Mom &m){
  int k=a[0],n=L[k].size();
  for(int v=lo;v<hi;v+=256){alignas(64) U z[256]={};alignas(64) W val[256];int ids[256],nh=0;
   int len=std::min(hi-v,256);
   for(int j=0;j<=k;j++){const W *b=col[k].data()+j*n+v;U c=m.a[0][j];
    for(int e=0;e<len;e++)z[e]+=c*b[e];}
   for(int e=0;e<len;e++)val[e]=z[e]%P;
   for(int e=0;e<len;e++){ids[nh]=e;nh+=W(val[e]-low)<width;}
   for(int u=0;u<nh;u++){int e=ids[u];const W *b=L[k][v+e].h[1];U s=0;
    for(int j=0;j<=k;j++)s+=U(b[j])*m.a[1][j];
    W second=s%P;
    if(target<0)*out++=(U(val[e])<<30)|second;
    else if(second==W(target))*out++=scanned+e;
   }
   scanned+=len;
  }
 }
 void walk(int i,int lower,U left,U right,const Mom &m){
  if(!i){leaves(lower+int(left),lower+int(right),m);return;}
  int k=a[i],n=L[k].size(),g=start[i],h=i-g+1;
  U pref=pre[g],all=pref*C(n-lower+h-1,h);assert(left<right&&right<=all);
  auto skip=[&](int v){return all-pref*C(n-v+h-1,h);};
  int v=lower;if(left){if(h==1)v+=left/pref;else for(int end=n;v+1<end;){
   int mid=(v+end)/2;if(skip(mid)<=left)v=mid;else end=mid;}}
  U at=skip(v);
  for(;at<right;v++){assert(v<n);U next=at+pref*C(n-v+h-2,h-1);Mom child;
   for(int t=0;t<2;t++)for(int j=0;j<=deg[i-1];j++){U s=0;
    for(int e=0;e<=k;e++)s+=U(L[k][v].h[t][e])*m.a[t][j+e];
    child.a[t][j]=s%P;}
   walk(i-1,a[i-1]==k?v:0,std::max(left,at)-at,std::min(right,next)-at,child);at=next;}
 }
};
extern "C" int block(const int *a,int n,U lo,U hi,W l,W h,int target,U *dst){
 Search s(a,n,dst,l,h,target);assert(lo<hi&&hi<=s.pre[n]&&s.deg[n-1]==30);
 s.walk(n-1,0,lo,hi,M);assert(s.scanned==hi-lo);return s.out-dst;}
struct __attribute__((packed)) Six{W l;uint16_t h;};
static_assert(sizeof(Six)==6);
struct Bucket{int fd,used;W count;Six buf[8192];};
static std::vector<Bucket>B;
static bool flush(Bucket &b){const char *s=(const char*)b.buf;int n=6*b.used;
 while(n){ssize_t w=write(b.fd,s,n);if(w<=0)return false;s+=w;n-=w;}b.used=0;return true;}
extern "C" void buckets(int n,const int *fds){B.clear();B.resize(n);
 for(int i=0;i<n;i++)B[i].fd=fds[i];}
extern "C" int put(const U *x,int n,W low,W *counts){
 for(int i=0;i<n;i++){W d=W(x[i]>>30)-low;auto &b=B.at(d>>18);
  U key=(U(d&262143)<<30)|(x[i]&((1u<<30)-1));
  b.buf[b.used++]={W(key),uint16_t(key>>32)};b.count++;
  if(b.used==8192&&!flush(b))return -1;}
 for(size_t i=0;i<B.size();i++)counts[i]=B[i].count;return 0;}
extern "C" int finish(){for(auto &b:B)if(!flush(b))return -1;return 0;}
extern "C" int inspect(const Six *raw,int n,U *first,U *hits,int capacity){
 W cnt[256]={},off[257]={},pos[256],fill[256]={};alignas(64) U small[256][16];
 for(int i=0;i<n;i++)cnt[raw[i].h>>8]++;
 for(int g=0;g<256;g++)off[g+1]=off[g]+cnt[g];memcpy(pos,off,sizeof(pos));
 std::vector<U> arr(n);
 for(int i=0;i<n;i++){unsigned g=raw[i].h>>8,u=fill[g];
  small[g][u]=(U(raw[i].h)<<32)|raw[i].l;
  if(++u==16){memcpy(arr.data()+pos[g],small[g],128);pos[g]+=16;u=0;}fill[g]=u;}
 for(int g=0;g<256;g++)if(fill[g])memcpy(arr.data()+pos[g],small[g],fill[g]*8);
 int nh=0;U pairs=0;std::vector<U> seen;
 for(int g=0;g<256;g++){W hist[1024]={};size_t cap=2;
  while(cap<cnt[g]+cnt[g]/2+1)cap*=2;seen.assign(cap,0);size_t mask=cap-1;
  for(W j=off[g];j<off[g+1];j++){U key=arr[j],tag=key+1;
   pairs+=hist[(key>>30)&1023]++;size_t h=key&mask;
   while(seen[h]&&seen[h]!=tag)h=(h+1)&mask;
   if(seen[h]){if(nh<capacity)hits[nh]=key;nh++;}else seen[h]=tag;}}
 *first=pairs;return nh;}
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
                assert len(stack)>1
                stack.pop()
        assert stack==[0]
    assert len(g)==31 and len(g[0])==len(words)
    return g

M=np.array([[pow(1-pow(q,j,p),-1,p) for j in range(1,32)] for q in (3,9)],np.uint32)

def residue(words):
    g=children(words)
    key=0
    for moments in M.tolist():
        H={}
        for i in reversed(range(31)):
            f=[0,1]
            for u in g[i]:
                h=H.pop(u)
                z=[0]*(len(f)+len(h)-1)
                for j,a in enumerate(f):
                    for k,b in enumerate(h):
                        z[j+k]+=a*b
                f=[a%p for a in z]
            s=sum(a*b for a,b in zip(moments,f[1:]))%p
            H[i]=[s]+[(-a)%p for a in f[1:]]
        key=(key<<30)|s
    return key

def coefficients(words,w):
    bits=comb(w+30,30).bit_length()
    mask=(1<<(bits*(w+1)))-1
    g=children(words)
    rows={}
    for i in reversed(range(31)):
        row=[1<<(bits*j) for j in range(w+1)]
        for u in g[i]:
            child=rows.pop(u)
            s=sum(child)
            row=[(x*(s-y))&mask for x,y in zip(row,child)]
        rows[i]=row
    s=sum(rows[0])
    return [(s>>(bits*j))&((1<<bits)-1) for j in range(w+1)]

def parallel(fn,items):
    with ThreadPoolExecutor(max_workers=2) as pool:
        q=deque()
        for item in items:
            q.append(pool.submit(fn,item))
            if len(q)==3:
                yield q.popleft().result()
        while q:
            yield q.popleft().result()

with tempfile.TemporaryDirectory(prefix="ps31-") as tmp:
    so=Path(tmp)/"s.so"
    subprocess.run(["c++","-O3","-march=native","-std=c++17","-shared","-fPIC",
                    "-x","c++","-","-o",str(so)],input=src,text=True,check=True)
    lib=ct.CDLL(str(so))
    ptr,I,U,W=ct.c_void_p,ct.c_int,ct.c_uint64,ct.c_uint32
    for name,args,ret in [("init",[ptr],None),("nr",[I],I),("word",[I,I],U),
                          ("block",[ptr,I,U,U,W,W,I,ptr],I),("buckets",[I,ptr],None),
                          ("put",[ptr,I,W,ptr],I),("finish",[],I),("inspect",[ptr,I,ptr,ptr,I],I)]:
        f=getattr(lib,name)
        f.argtypes,f.restype=args,ret
    lib.init(M.ctypes.data)
    nr=[0]+[lib.nr(k) for k in range(1,16)]
    def count(a):
        return prod(comb(nr[k]+v-1,v) for k,v in Counter(a).items())
    P=list(profiles(30,15))
    A=[np.array(a,np.int32) for a in P]
    sizes=[count(a) for a in P]
    assert len(P)==5096 and sum(sizes)==40330829030
    cap=1<<21
    tasks=[(i,x,min(x+cap,n)) for i,n in enumerate(sizes) for x in range(0,n,cap)]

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

    def evaluate(task,l,h,target=-1):
        i,a,b=task
        z=np.empty(b-a,np.uint64)
        n=lib.block(A[i].ctypes.data,len(P[i]),a,b,l,h,target,z.ctypes.data)
        assert 0<=n<=len(z)
        return z[:n]

    for i,a,b in [(0,12340000,12345000),(P.index((10,10,10)),781,9000),(len(P)-1,0,1)]:
        task=(i,a,b)
        z=evaluate(task,0,p)
        for j in (0,len(z)//2,len(z)-1):
            key=int(z[j])
            first,second=divmod(key,1<<30)
            assert residue(limbs(i,a+j))==key
            assert np.array_equal(evaluate(task,first,first+1,second),np.flatnonzero(z==key))

    def inspect(raw):
        hits=np.empty(16,np.uint64);first=np.empty(1,np.uint64)
        while True:
            nh=lib.inspect(raw.ctypes.data,len(raw),first.ctypes.data,hits.ctypes.data,len(hits))
            if nh<=len(hits):return int(first[0]),hits[:nh]
            hits=np.empty(nh,np.uint64)

    dtype=np.dtype([("lo","<u4"),("hi","<u2")])
    rng=np.random.default_rng(31211)
    x=rng.integers(0,1<<48,size=100000,dtype=np.uint64)
    x=np.concatenate((x,x[::7],x[::183],np.zeros(3,np.uint64)))
    raw=np.empty(len(x),dtype);raw["lo"]=x;raw["hi"]=x>>32
    f,h=inspect(raw);s=np.sort(x)
    _,c=np.unique(x>>30,return_counts=True)
    assert f==int((c*(c-1)//2).sum()) and np.array_equal(np.sort(h),s[1:][s[1:]==s[:-1]])

    def interval(low,high):
        assert 0<=low<high<=p
        limit=min(21_000_000_000,shutil.disk_usage(tmp).free//4)
        assert limit>=6*sum(sizes)*(high-low)//p+20_000_000
        nb=(high-low+262143)//262144
        files=[tempfile.TemporaryFile(dir=tmp) for _ in range(nb)]
        fd=np.array([f.fileno() for f in files],np.int32)
        lib.buckets(nb,fd.ctypes.data)
        stops=np.empty((len(tasks),nb),np.uint32)
        tested=kept=0
        for ix,z in enumerate(parallel(lambda task:evaluate(task,low,high),tasks)):
            i,a,b=tasks[ix];tested+=b-a;kept+=len(z)
            assert 6*kept<=limit
            if lib.put(z.ctypes.data,len(z),low,stops[ix].ctypes.data):
                raise OSError("bucket write failed")
        assert lib.finish()==0 and tested==sum(sizes) and sum(map(int,stops[-1]))==kept
        del z
        print("enumerated",tested,"retained in",(low,high),kept,
              "elapsed",round(time.monotonic()-clock,1),flush=True)

        def audit(b):
            f=files[b];f.seek(0)
            raw=np.fromfile(f,dtype);f.close()
            assert len(raw)==int(stops[-1,b])
            first,hits=inspect(raw)
            found={}
            for val in np.unique(hits):
                u=int(val)
                pos=np.flatnonzero((raw["hi"]==(u>>32)) & (raw["lo"]==(u&0xffffffff)))
                assert len(pos)==1+np.count_nonzero(hits==val)
                key=((low+(b<<18)+(u>>30))<<30)|(u%2**30)
                found[key]=(len(pos),set(map(int,stops[:,b].searchsorted(pos,side="right"))))
            return len(raw),first,found

        rejected=Counter();last=None
        total=pair1=tied=equal=0
        for b,(n,f,hits) in enumerate(parallel(audit,range(nb))):
            total+=n;pair1+=f
            for key,(expected,blocks) in sorted(hits.items()):
                first,second=divmod(key,1<<30)
                ids=[]
                for ix in blocks:
                    i,a,_=tasks[ix]
                    ids.extend((i,a+int(j)) for j in evaluate(tasks[ix],first,first+1,second))
                assert len(ids)==len(set(ids))==expected
                tied+=comb(expected,2)
                for u,v in combinations(sorted(ids),2):
                    T,V=limbs(*u),limbs(*v)
                    assert T!=V and residue(T)==residue(V)==key
                    for w in (16,32,64,128,256,465):
                        x,y=coefficients(T,w),coefficients(V,w)
                        d=next((d for d in range(w+1) if x[d]!=y[d]),None)
                        if d is not None:
                            rejected[d]+=1
                            rec=(d,first,second,T,V,x[d],y[d])
                            if last is None or rec>last:last=rec
                            break
                    else:
                        num=x[:]
                        for k in range(1,32):
                            for j in range(465,k-1,-1):num[j]-=num[j-k]
                        print("COUNTEREXAMPLE:",T,V,"numerator ascending:",num,flush=True)
                        equal+=1
            if (b+1)%64==0:
                print("audited",(low,low+((b+1)<<18)),total,pair1,tied,
                      sorted(rejected.items()),"equal",equal,flush=True)
        assert total==kept and tied==sum(rejected.values())+equal
        print("INTERVAL RESULT",(low,high),total,pair1,tied,sorted(rejected.items()),
              "equal",equal,"last rejection",last,"elapsed",round(time.monotonic()-clock,2),flush=True)
        return total,pair1,tied,rejected,equal

    records=[
        (3361039568,67898365925,57,[0,2,2,8,31,13,1,0]),
        (3360857426,67891850571,70,[0,6,13,18,21,11,1,0]),
        (3360960007,67895392092,58,[0,0,11,15,19,11,2,0]),
        (3360936276,67894336714,66,[0,1,6,19,20,15,5,0]),
        (3360831317,67890726928,73,[0,3,8,26,24,10,2,0]),
        (3360852006,67891073799,67,[0,4,6,24,20,10,2,1]),
        (3360892079,67892589770,68,[1,0,9,27,20,10,0,1]),
        (3360896237,67892812671,66,[1,1,12,15,28,7,2,0]),
        (3360919602,67894401169,71,[0,4,9,21,27,7,3,0]),
        (3360840878,67891272652,75,[1,2,9,19,24,16,4,0]),
    ]
    assert all(t==sum(hist) for _,_,t,hist in records)
    completed=[(n,f,t,Counter(dict(enumerate(hist,9))),0) for n,f,t,hist in records]
    for shard in (10,11):
        completed.append(interval(p*shard//12,p*(shard+1)//12))
        classes=sum(r[0] for r in completed)
        first=sum(r[1] for r in completed)
        joint=sum(r[2] for r in completed)
        hist=sum((r[3] for r in completed),Counter())
        equal=sum(r[4] for r in completed)
        assert sum(hist.values())+equal==joint
        print("CUMULATIVE [0,",p*(shard+1)//12,"):",classes,first,joint,
              sorted(hist.items()),"equal",equal,flush=True)
        if shard==11:
            assert classes==40330829030
        elif time.monotonic()-clock>137:
            break
```

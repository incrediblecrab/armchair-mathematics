```python
from math import comb, isqrt, log, ceil
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
import ctypes as ct
import subprocess, shutil
import numpy as np

# Stream the collisions of one ternary join directly into the next prime.
# Store words as two half-indices, not lists of large integer moments. For
# n odd the two necessary additive moments have exponents 1 and 3.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <vector>
#include <limits>
using namespace std;
using u=uint32_t; using I=uint64_t;
static const int J=12;
static const u unit=65537u, guard=0x80008000u;
static int stages,pr[J],width[J],hs[J],ng;
static I tick,limitq; static bool stopped;
static chrono::steady_clock::time_point deadline;
static I* hist;
static inline u norm(u x,u p){
    return x-(((x+(32768u-p)*unit)&guard)>>15)*p;
}
static inline u add(u a,u b,u p){return norm(a+b,p);}
static inline u sub(u a,u b,u p){return norm(a+p*unit-b,p);}
static I pow3(int k){I r=1;while(k-->0)r*=3;return r;}
static inline u mix(u x){
    x^=x>>16; x*=0x7feb352du; x^=x>>15;
    x*=0x846ca68bu; return x^(x>>16);
}
struct Half{
    struct Chunk{u len; vector<u> a[J];};
    vector<Chunk> cs;
    void init(int start,int len,int j,const u* cols,int stride){
        for(int i=0;i<len;i+=7){
            int d=min(7,len-i);
            cs.emplace_back();auto &c=cs.back();c.len=pow3(d);
            for(int t=j;t<stages;t++){
                auto &a=c.a[t];a.resize(c.len);a[0]=0;
                int h=1;
                for(int l=0;l<d;l++){
                    u v=cols[t*stride+start+i+l],w=add(v,v,pr[t]);
                    for(int z=0;z<h;z++){
                        a[z+h]=add(a[z],v,pr[t]);
                        a[z+2*h]=add(a[z],w,pr[t]);
                    }
                    h*=3;
                }
            }
        }
    }
    inline u eval(I w,int j)const{
        u x=0;
        for(auto &c:cs){
            // Except for the last chunk the divisor is the constant 3^7.
            if(&c==&cs.back())return add(x,c.a[j][w],pr[j]);
            x=add(x,c.a[j][w%2187],pr[j]);w/=2187;
        }
        return x;
    }
};
struct Join{
    Half a,b;vector<int32_t> head,next;vector<u> key;
    u mask;bool dense;I M,Q;
    inline u bucket(u v,int j)const{
        return dense?(v>>16)*pr[j]+(v&65535u):mix(v)&mask;
    }
};
static Join *tab;
static void walk(int j,const u* old,int first){
    if(stopped)return;
    auto &v=tab[j];
    for(I i=0;i<v.Q;i++){
        if((++tick&65535)==0 &&
           (tick>limitq || chrono::steady_clock::now()>deadline)){
            stopped=true;return;
        }
        u want=sub(sub(0,old[j],pr[j]),v.b.eval(i,j),pr[j]);
        for(int z=v.head[v.bucket(want,j)];z>=0;z=v.next[z]){
            if(!v.dense && v.key[z]!=want)continue;
            int f=first;
            if(j==0){
                I w=(I)z+i*v.M;
                if(!w)continue;
                f=0;while(w%3==0){++f;w/=3;}
                if(f>=ng)continue;
            }
            hist[j*ng+f]++;
            if(j+1<stages){
                u nx[J]={};
                for(int t=j+1;t<stages;t++)
                    nx[t]=add(old[t],add(v.a.eval(z,t),v.b.eval(i,t),pr[t]),pr[t]);
                walk(j+1,nx,f);
                if(stopped)return;
            }
        }
    }
}
extern "C" int stream(int st,int group,int stride,const int* p,const int* w,
                      const int* h,const int* dense,const u* cols,I* out,
                      I querycap,int seconds){
    stages=st;ng=group;hist=out;tick=0;limitq=querycap;stopped=false;
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    vector<Join> tables(st);tab=tables.data();
    for(int j=0;j<st;j++)pr[j]=p[j];
    for(int j=0,pos=0;j<st;pos+=w[j],j++){
        auto &v=tab[j];v.M=pow3(h[j]);v.Q=pow3(w[j]-h[j]);
        v.a.init(pos,h[j],j,cols,stride);v.b.init(pos+h[j],w[j]-h[j],j,cols,stride);
        v.dense=dense[j];
        u nb=1;while(nb<v.M)nb*=2;
        v.mask=nb-1;
        v.head.assign(v.dense?p[j]*p[j]:nb,-1);v.next.resize(v.M);
        if(!v.dense)v.key.resize(v.M);
        for(I i=0;i<v.M;i++){
            u k=v.a.eval(i,j),b=v.bucket(k,j);
            if(!v.dense)v.key[i]=k;
            v.next[i]=v.head[b];v.head[b]=(int)i;
        }
    }
    u zero[J]={};
    walk(0,zero,-1);
    return stopped?1:0;
}
'''

def primes(a,b):
    return [p for p in range(a,b+1) if p>=2 and all(p%d for d in range(2,isqrt(p)+1))]

def plan(n,s,e,ps,budget=430*2**20):
    pred=1.0
    used=0
    pos=s
    stages=[]
    for p in ps[:10]:
        t=n-p+1
        K=t-pos
        if not stages and K<e-s+1:
            break
        if not 1<=K<=38:
            break
        opts=[]
        for h in range(min(K,16)+1):
            M=3**h
            Q=pred*3**(K-h)
            sp=4*((1<<(M-1).bit_length())+2*M)
            de=4*(p*p+M)
            mem=min(sp,de)
            if mem+used>budget or Q>220000000: continue
            opts.append((M+1.5*Q+mem/500,h,mem,int(de<sp)))
        if not opts: break
        _,h,mem,dense=min(opts)
        used+=mem
        stages.append((p,K,h,dense))
        pred=max(1.,pred*3**K/p**2)
        pos=t
        if len(stages)>=3 and pred<1.01:
            # One extra short stage protects against structured residues.
            if len(stages)>=5: break
    return stages

def invoke(fn,n,s,e,stages,sec):
    pp,K,H,de=map(list,zip(*stages))
    D=sum(K)
    assert e-s<K[0] and D<256 and max(pp)<16000
    C=np.empty((len(pp),D),dtype=np.uint32)
    for j,p in enumerate(pp):
        r=n-p
        for i in range(D):
            d=s+i
            v=((-1)**d*comb(r,min(d,r-d))*(2*d-n)**(n%2))%p if d<=r else 0
            C[j,i]=v+65536*((v*(2*d-n)**2)%p)
    ng=e-s+1
    counts=np.zeros((len(pp),ng),dtype=np.uint64)
    A=lambda x:np.asarray(x,dtype=np.int32)
    ret=fn(len(pp),ng,D,A(pp),A(K),A(H),A(de),C,counts,500000000,sec)
    return ret,counts.tolist()

def main():
    cc=next((shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x)),None)
    assert cc
    with TemporaryDirectory() as td:
        f=Path(td)/"stream.cpp";lib=Path(td)/"stream.so"
        f.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(f),"-o",str(lib)],check=True)
        fn=ct.CDLL(str(lib)).stream
        arr=lambda t:np.ctypeslib.ndpointer(dtype=t,flags="C_CONTIGUOUS")
        fn.argtypes=[ct.c_int]*3+[arr(np.int32)]*4+[arr(np.uint32),arr(np.uint64),
                                                 ct.c_uint64,ct.c_int]
        fn.restype=ct.c_int
        for n,s,e,ps in [(43,3,4,[37,31]),(57,3,4,[53,47]),(59,5,6,[53,47])]:
            sts=plan(n,s,e,ps)
            assert len(sts)==2
            ret,counts=invoke(fn,n,s,e,sts,10)
            assert not ret
            for j,p in enumerate(ps):
                ref=[0]*(e-s+1)
                cols=[((-1)**k*comb(n,k)*(2*k-n)**(n%2),
                       (-1)**k*comb(n,k)*(2*k-n)**(2+n%2)) for k in range(s,n-p+1)]
                for v in product(range(3),repeat=len(cols)):
                    i=next((i for i,x in enumerate(v) if x),len(v))
                    if i>=len(ref):continue
                    if all(sum(x*c[a] for x,c in zip(v,cols))%q==0
                           for q in ps[:j+1] for a in range(2)):
                        ref[i]+=1
                assert counts[j]==ref,(counts,ref)
            print("multi-prime ternary control",n,counts,flush=True)

        n=8225
        groups=[(233,235),(437,440),(815,815),(833,833),(943,947),(1279,1283),
                (1705,1709),(2447,2447),(3079,3079)]
        left=set(d for s,e in groups for d in range(s,e+1))
        clock=monotonic()
        for attempt in range(2):
            for low,high in groups:
                rem=sorted(left.intersection(range(low,high+1)))
                if not rem or monotonic()-clock>232: continue
                s=(rem[0] if not attempt else rem[(len(rem)-1)//2])
                if attempt and len(rem)>1 and s==rem[0]: s=rem[-1]
                e=rem[-1]
                ps=primes(n//2+1,n-s)[::-1]
                stages=plan(n,s,e,ps)
                print("planned",s,e,"(p,width,stored trits)",[x[:3] for x in stages],
                      "first available widths",[n-ps[0]+1-s]+[p-q for p,q in zip(ps,ps[1:5])],
                      flush=True)
                if not stages:continue
                ret,c=invoke(fn,n,s,e,stages,max(1,min(46,int(clock+239-monotonic()))))
                print("stream",s,e,"complete",not ret,"counts by stage and minimum",c,
                      "elapsed",round(monotonic()-clock,2),flush=True)
                if not ret:
                    left.difference_update(s+i for i,v in enumerate(c[-1]) if not v)
        print("unresolved minima (without using binary-prefix division)",sorted(left),
              "elapsed",round(monotonic()-clock,2),flush=True)
main()
```

```python
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_int64, c_uint64
from functools import cache
from math import comb, factorial
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

# Remaining case not already exhausted without a pure-window bound:
# w=10, constant coefficient (n=16), smallest selected trace has <=3 chords.
# Condition on that trace. Keep earlier indices for ear-star accounting,
# but not as outsider candidates.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
static int pc(U x){return __builtin_popcountll(x);}
static int lo(U x){return __builtin_ctzll(x);}

extern "C" int check(int N,const U *a,const I *s,const I *o,int root,
                     I target,int *stats){
    int B=N/64;
    vector<U> M(size_t(N)*B),D,live(B),gone(B),rem(B),ch(B);
    vector<I> cap(N,INT64_MAX);
    for(int i=0;i<N;i++) if(a[i]){
        if(i>=root) live[i/64]|=U(1)<<(i%64);
        U *p=&M[size_t(i)*B];
        for(int j=0;j<N;j++) if(a[i]&a[j]) p[j/64]|=U(1)<<(j%64);
    }
    D=M;
    U rb=U(1)<<(root%64);
    for(int it=1;;it++){
        fill(gone.begin(),gone.end(),0);
        int nv=0,ne=0;
        for(int i=root;i<N;i++) if(live[i/64]&(U(1)<<(i%64))){
            U *di=&D[size_t(i)*B],*mi=&M[size_t(i)*B];
            I retained=0,ub=0;
            for(int z=0;z<B;z++){
                rem[z]=di[z]&live[z];
                retained+=pc(mi[z])*s[z];
            }
            U common=a[root]&a[i];
            for(int b=0;b<B;){
                if(!rem[b]){++b;continue;}
                copy(rem.begin()+b,rem.end(),ch.begin()+b);
                I top=0;
                for(int z=b;z<B;z++) while(ch[z]){
                    int t=lo(ch[z]),j=64*z+t;
                    common&=a[j];
                    top=max(top,o[z]);
                    rem[z]^=U(1)<<t;
                    const U *dj=&D[size_t(j)*B];
                    for(int h=z;h<B;h++) ch[h]&=~dj[h];
                }
                ub+=top;
            }
            cap[i]=min(cap[i],ub);
            if(common || cap[i]+retained<=target){
                gone[i/64]|=U(1)<<(i%64);
                ++nv;
            }
        }
        stats[0]=it;
        if(gone[root/64]&rb) return 1;
        for(int z=0;z<B;z++) live[z]&=~gone[z];
        for(int i=root;i<N;i++) if(live[i/64]&(U(1)<<(i%64))){
            U *di=&D[size_t(i)*B],*mi=&M[size_t(i)*B];
            for(int b=i/64;b<B;b++){
                U c=di[b]&live[b];
                if(b==i/64) c&=~((U(1)<<(i%64))-1);
                while(c){
                    int t=lo(c),j=64*b+t;
                    c&=c-1;
                    if(i==j) continue;
                    I u=min(cap[i],cap[j]);
                    const U *mj=&M[size_t(j)*B];
                    for(int h=0;h<B;h++) u+=pc(mi[h]&mj[h])*s[h];
                    if(u<=target){
                        di[b]&=~(U(1)<<t);
                        D[size_t(j)*B+i/64]&=~(U(1)<<(i%64));
                        ++ne;
                    }
                }
            }
        }
        for(int z=0;z<B;z++) live[z]&=D[size_t(root)*B+z];
        if(!nv && !ne){
            stats[1]=0;
            for(U x:live) stats[1]+=pc(x);
            return 0;
        }
    }
}
'''
w=10
chords=[(i,j) for i in range(w) for j in range(i+2,w)]
bit={h:1<<i for i,h in enumerate(chords)}

@cache
def tr(i,j):
    if j-i<=1: return (0,)
    return tuple(a|b|bit.get((i,k),0)|bit.get((k,j),0)
                 for k in range(i+1,j) for a in tr(i,k) for b in tr(k,j))

m=sorted(tr(0,w),key=lambda x:(x.bit_count(),x))
assert len(set(m))==len(m)==4862 and m[0]==0
def W(r,q):
    b=factorial(q-1)*factorial(q+r)
    a=(r+1)*factorial(2*q+r-2)
    assert a%b==0
    return a//b

groups={d:[x for x in m if x.bit_count()==d] for d in range(1,9)}
roots=[x for x in m if 1<=x.bit_count()<=3]
total=comb(26,13)//14
assert len(roots)==153 and total==sum(W(9-x.bit_count(),5) for x in m)==742900

with TemporaryDirectory(prefix="anchored_ear_") as tmp:
    p=Path(tmp)
    (p/"a.cpp").write_text(cpp)
    run([which("c++"),"-O3","-std=c++17","-march=native","-shared","-fPIC",
         str(p/"a.cpp"),"-o",str(p/"a.so")],check=True)
    lib=CDLL(str(p/"a.so"))
    lib.check.argtypes=[c_int,POINTER(c_uint64),POINTER(c_int64),POINTER(c_int64),
                        c_int,c_int64,POINTER(c_int)]
    hist=Counter()
    unresolved=[]
    start=monotonic()
    for x in roots:
        a=[];s=[];o=[]
        for d,g in groups.items():
            gg=[y for y in g if y&x]
            nb=(len(gg)+63)//64
            a.extend(gg+[0]*(64*nb-len(gg)))
            sv=W(9-d,5)
            s.extend([sv]*nb)
            o.extend([W(9-d,6)-sv]*nb)
        root=a.index(x)
        assert all((y.bit_count(),y)<(x.bit_count(),x) for y in a[:root] if y)
        assert all((y.bit_count(),y)>=(x.bit_count(),x) for y in a[root:] if y)
        stat=(c_int*2)()
        done=lib.check(len(a),(c_uint64*len(a))(*a),(c_int64*len(s))(*s),
                       (c_int64*len(o))(*o),root,total,stat)
        if done:
            hist[(x.bit_count(),stat[0])]+=1
        else:
            unresolved.append((hex(x),stat[0],stat[1]))
    print("w=10 n=16 anchored eliminations (trace size,round):",sorted(hist.items()))
    print("unresolved:",unresolved,"elapsed:",round(monotonic()-start,2))
```

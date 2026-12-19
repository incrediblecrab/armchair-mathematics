```python
from ctypes import CDLL, POINTER, c_int, c_int64, c_uint64
from functools import cache
from math import comb, factorial, gcd
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

# Certify all polynomial coefficients, including the leading one, using
# no assumed coefficientwise pure-window bound. First try every nonempty
# trace; use the finite small-trace reduction only if necessary.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
static int pc(U x){return __builtin_popcountll(x);}
static int low(U x){return __builtin_ctzll(x);}

extern "C" int check(int N,const U *a,const I *sb,const I *pay,int k,
                     I total,int *log){
    int B=N/64;
    vector<U> M(size_t(N)*B), D, live(B),gone(B),rem(B),ch(B);
    vector<I> cap(N,INT64_MAX);
    for(int i=0;i<N;i++){
        if(pc(a[i])>k) live[i/64]|=U(1)<<(i%64);
        if(!a[i]) continue;
        U *p=&M[size_t(i)*B];
        for(int j=0;j<N;j++)
            if(a[i]&a[j]) p[j/64]|=U(1)<<(j%64);
    }
    D=M;
    for(int it=0;it<64;it++){
        fill(gone.begin(),gone.end(),0);
        int nv=0,ne=0,left=0;
        for(int i=0;i<N;i++) if(live[i/64]&(U(1)<<(i%64))){
            U *di=&D[size_t(i)*B],*mi=&M[size_t(i)*B];
            I compatible=0;
            for(int z=0;z<B;z++){
                rem[z]=di[z]&live[z];
                compatible+=pc(mi[z])*sb[z];
            }
            U common=a[i];
            I ub=0;
            for(int b=0;b<B;){
                if(!rem[b]){++b;continue;}
                copy(rem.begin()+b,rem.end(),ch.begin()+b);
                I top=0;
                for(int z=b;z<B;z++) while(ch[z]){
                    int t=low(ch[z]),j=64*z+t;
                    common&=a[j];
                    top=max(top,pay[z]);
                    rem[z]^=U(1)<<t;
                    const U *dj=&D[size_t(j)*B];
                    for(int v=z;v<B;v++) ch[v]&=~dj[v];
                }
                ub+=top;
            }
            cap[i]=min(cap[i],ub);
            if(common || cap[i]+compatible<=total){
                gone[i/64]|=U(1)<<(i%64);
                ++nv;
            }
        }
        for(int b=0;b<B;b++){live[b]&=~gone[b];left+=pc(live[b]);}
        for(int i=0;i<N;i++) if(live[i/64]&(U(1)<<(i%64))){
            U *di=&D[size_t(i)*B],*mi=&M[size_t(i)*B];
            for(int b=i/64;b<B;b++){
                U c=di[b]&live[b];
                if(b==i/64) c&=~((U(1)<<(i%64))-1);
                while(c){
                    int t=low(c),j=64*b+t;
                    c&=c-1;
                    if(i==j) continue;
                    I u=min(cap[i],cap[j]);
                    const U *mj=&M[size_t(j)*B];
                    for(int v=0;v<B;v++) u+=pc(mi[v]&mj[v])*sb[v];
                    if(u<=total){
                        di[b]&=~(U(1)<<t);
                        D[size_t(j)*B+i/64]&=~(U(1)<<(i%64));
                        ++ne;
                    }
                }
            }
        }
        log[3*it]=nv;log[3*it+1]=ne;log[3*it+2]=left;
        if(!left || (!nv&&!ne)) return it+1;
    }
    return 64;
}
'''

def linear_product(v, factors):
    p=[v]
    for b,a in factors:
        u=[0]*(len(p)+1)
        for j,c in enumerate(p):
            u[j]+=b*c
            u[j+1]+=a*c
        p=u
    return p

def weights(w):
    Q=16-w
    S,F={},{}
    for r in range(1,w):
        S[r]=linear_product(r+1,[(2*Q+j,2) for j in range(-2,r-3)]
                            +[(Q+j,1) for j in range(r,w)])
        F[r]=linear_product(2*(r+1),[(2*Q+j,2) for j in range(-1,r-1)]
                            +[(Q+j,1) for j in range(r+1,w)])
        for t in (0,1,7):
            q=Q+t
            scale=factorial(q-2)*factorial(q+w-1)
            den=factorial(2*q-3)
            for p,z in ((S[r],q-1),(F[r],q)):
                assert sum(c*t**j for j,c in enumerate(p))*den*factorial(z-1)*factorial(z+r)==scale*(r+1)*factorial(2*z+r-2)
    return S,F

def traces(w):
    bit={(i,j):1<<z for z,(i,j) in enumerate(
        (i,j) for i in range(w) for j in range(i+2,w))}
    @cache
    def tr(i,j):
        if j-i<=1: return (0,)
        return tuple(a|b|bit.get((i,h),0)|bit.get((h,j),0)
                     for h in range(i+1,j) for a in tr(i,h) for b in tr(h,j))
    m=sorted(tr(0,w),key=lambda x:(x.bit_count(),x))
    assert m[0]==0 and len(m)==len(set(m))==comb(2*w-2,w-1)//w
    rr=lambda x:w-1-x.bit_count()
    blocks=[]; a=[]
    for r in reversed(range(1,w)):
        g=[x for x in m if rr(x)==r]
        pad=(-len(g))%64
        a.extend(g+[0]*pad)
        blocks.extend([r]*((len(g)+pad)//64))
    return m,blocks,(c_uint64*len(a))(*a)

with TemporaryDirectory(prefix="ear_cert_") as tmp:
    p=Path(tmp)
    (p/"c.cpp").write_text(cpp)
    run([which("c++"),"-O3","-std=c++17","-march=native","-shared","-fPIC",
         str(p/"c.cpp"),"-o",str(p/"c.so")],check=True)
    lib=CDLL(str(p/"c.so"))
    lib.check.argtypes=[c_int,POINTER(c_uint64),POINTER(c_int64),POINTER(c_int64),
                        c_int,c_int64,POINTER(c_int)]
    clock=monotonic()
    for w in (10,9):
        m,blocks,a=traces(w)
        S,F=weights(w)
        for j in [0,w-1,*range(1,w-1)]:
            s={r:v[j] for r,v in S.items()}
            o={r:v[j]-s[r] for r,v in F.items()}
            d=gcd(*s.values(),*o.values())
            s={r:c//d for r,c in s.items()}
            o={r:c//d for r,c in o.items()}
            assert min(o.values())>=0
            rr=lambda x:w-1-x.bit_count()
            total=sum(s[rr(x)] for x in m)
            assert total==sum(s[rr(x)]+o[rr(x)] for x in m if x&1)
            assert total+sum(o[rr(x)] for x in m)<2**62
            A64=c_int64*len(blocks)
            for k in (0,3):
                log=(c_int*192)()
                nr=lib.check(len(a),a,A64(*(s[r] for r in blocks)),
                             A64(*(o[r] for r in blocks)),k,total,log)
                left=list(log[2:3*nr:3])
                print("w",w,"degree",j,"excluded sizes <=",k,
                      "survivors by round",left,"sec",round(monotonic()-clock,2),flush=True)
                if left[-1]==0: break
            else:
                print("UNRESOLVED COEFFICIENT",w,j,flush=True)
```

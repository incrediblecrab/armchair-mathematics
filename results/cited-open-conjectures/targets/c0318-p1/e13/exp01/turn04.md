```python
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_int64, c_uint64
from functools import cache
from math import comb, factorial, gcd
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

source = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <vector>
using namespace std;
using U = uint64_t;
using I = int64_t;
static int pc(U x) { return __builtin_popcountll(x); }
static int low(U x) { return __builtin_ctzll(x); }

// Each 64-index block has one r value. Padding indices are never live.
extern "C" int peel(int N, const U *a, const int *r, const int *level,
                    const I *s, const I *o, int k, I total, int *log,
                    int limit) {
    auto start = chrono::steady_clock::now();
    const int B=N/64;
    vector<U> M(size_t(N)*B), D(size_t(N)*B), live(B), gone(B), rem(B), choices(B);
    vector<I> Ucap(N,total), sw(B);
    for(int b=0;b<B;++b) sw[b]=s[level[b]];
    for(int i=0;i<N;++i) {
        if(pc(a[i])>k) live[i/64] |= U(1)<<(i%64);
        if(!a[i]) continue;
        U *p=&M[size_t(i)*B];
        for(int j=0;j<N;++j) if(a[i]&a[j]) p[j/64] |= U(1)<<(j%64);
    }
    D=M;
    for(int round=0;round<60;++round) {
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit)
            return -2;
        fill(gone.begin(),gone.end(),0);
        int nv=0,ne=0,nlive=0;
        for(int i=0;i<N;++i) if((live[i/64]>>(i%64))&1) {
            U *di=&D[size_t(i)*B], *mi=&M[size_t(i)*B];
            I compatible=0;
            for(int z=0;z<B;++z) {
                rem[z]=di[z]&live[z];
                compatible+=pc(mi[z])*sw[z];
            }
            U common=~U(0);
            I ub=0;
            for(int first=0;first<B;) {
                while(first<B && !rem[first]) ++first;
                if(first==B) break;
                copy(rem.begin()+first,rem.end(),choices.begin()+first);
                I top=0;
                for(int b=first;b<B;++b) while(choices[b]) {
                    int t=low(choices[b]), j=64*b+t;
                    common &= a[j];
                    top=max(top,o[r[j]]);
                    rem[b] ^= U(1)<<t;
                    const U *dj=&D[size_t(j)*B];
                    for(int z=b;z<B;++z) choices[z] &= ~dj[z];
                }
                ub+=top;
            }
            Ucap[i]=min(Ucap[i],ub);
            if(common || Ucap[i]+compatible<=total) {
                gone[i/64] |= U(1)<<(i%64);
                ++nv;
            }
        }
        for(int b=0;b<B;++b) {
            live[b] &= ~gone[b];
            nlive+=pc(live[b]);
        }
        for(int i=0;i<N;++i) if((live[i/64]>>(i%64))&1) {
            U *di=&D[size_t(i)*B], *mi=&M[size_t(i)*B];
            for(int b=i/64;b<B;++b) {
                U cand=di[b]&live[b];
                if(b==i/64) cand &= (~U(1)<<(i%64));
                while(cand) {
                    int t=low(cand), j=b*64+t;
                    cand &= cand-1;
                    const U *mj=&M[size_t(j)*B];
                    I cap=min(Ucap[i],Ucap[j]);
                    for(int z=0;z<B;++z) cap+=pc(mi[z]&mj[z])*sw[z];
                    if(cap<=total) {
                        di[b] &= ~(U(1)<<t);
                        D[size_t(j)*B+i/64] &= ~(U(1)<<(i%64));
                        ++ne;
                    }
                }
            }
        }
        log[3*round]=nv;
        log[3*round+1]=ne;
        log[3*round+2]=nlive;
        if(!nlive || (!nv && !ne)) return round+1;
    }
    return -1;
}
'''

def cat(j):
    return comb(2*j,j)//(j+1)

def W(j,q):
    a=(j+1)*factorial(2*q+j-2)
    b=factorial(q-1)*factorial(q+j)
    assert a%b==0
    return a//b

def setup(w):
    chords=[(i,j) for i in range(w) for j in range(i+2,w)]
    bit={h:1<<i for i,h in enumerate(chords)}
    @cache
    def triang(l,u):
        if u-l<=1:
            return (0,)
        return tuple(a|b|bit.get((l,j),0)|bit.get((j,u),0)
                     for j in range(l+1,u) for a in triang(l,j) for b in triang(j,u))
    m=sorted(triang(0,w),key=lambda x:(x.bit_count(),x))
    assert m[0]==0 and len(m)==len(set(m))==cat(w-1)
    groups=[[x for x in m if w-1-x.bit_count()==r] for r in range(w)]
    a=[]; rs=[]; lv=[]
    for r in reversed(range(1,w)):
        g=groups[r]
        a+=g; rs += [r]*len(g)
        pad=(-len(g))%64
        a += [0]*pad; rs += [-1]*pad
        lv += [r]*((len(g)+pad)//64)
    return (w,m,(c_uint64*len(a))(*a),(c_int*len(rs))(*rs),(c_int*len(lv))(*lv))

def poly(mult,factors):
    v=[mult]
    for b,a in factors:
        u=[0]*(len(v)+1)
        for i,x in enumerate(v):
            u[i]+=b*x; u[i+1]+=a*x
        v=u
    return v

def profiles(w):
    # t=n-16. Common scale: (q-2)!(q+w-1)!/(2q-3)!.
    q=16-w
    S=[[0]*w]; F=[[0]*w]
    for r in range(1,w):
        S.append(poly(r+1,[(2*q+j,2) for j in range(-2,r-3)]
                      +[(q+h,1) for h in range(r,w)]))
        F.append(poly(2*(r+1),[(2*q+j,2) for j in range(-1,r-1)]
                      +[(q+h,1) for h in range(r+1,w)]))
        assert len(S[-1])==len(F[-1])==w
        for t in (0,1,7):
            Q=q+t
            num=factorial(Q-2)*factorial(Q+w-1)
            den=factorial(2*Q-3)
            assert sum(v*t**i for i,v in enumerate(S[r]))*den==num*W(r,Q-1)
            assert sum(v*t**i for i,v in enumerate(F[r]))*den==num*W(r,Q)
    return S,F

with TemporaryDirectory(prefix="window_peel_") as d:
    p=Path(d)
    (p/"peel.cpp").write_text(source)
    cc=which("c++") or which("g++") or which("clang++")
    assert cc, "No native compiler; use the Python peeling implementation."
    run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",str(p/"peel.cpp"),
         "-o",str(p/"peel.so")],check=True)
    lib=CDLL(str(p/"peel.so"))
    lib.peel.argtypes=[c_int,POINTER(c_uint64),POINTER(c_int),POINTER(c_int),
                       POINTER(c_int64),POINTER(c_int64),c_int,c_int64,POINTER(c_int),c_int]
    wins={w:setup(w) for w in (9,10)}
    def check(w,label,s,f,kmax=None):
        _,m,a,rs,lv=wins[w]
        div=gcd(*s,*f)
        s=[x//div for x in s]; f=[x//div for x in f]
        o=[x-y for x,y in zip(f,s)]
        assert all(v>=0 for v in o)
        levels=[w-1-x.bit_count() for x in m]
        total=sum(s[r] for r in levels)
        assert total==sum(f[r] for x,r in zip(m,levels) if x&1)
        assert sum(f[r] for r in levels)+total<2**62
        k=min(f[r]//s[r] for x,r in zip(m,levels) if x)
        if kmax is not None: k=min(k,kmax)
        log=(c_int*180)()
        start=monotonic()
        rounds=lib.peel(len(a),a,rs,lv,(c_int64*w)(*s),(c_int64*w)(*o),k,total,log,35)
        history=[tuple(log[3*i:3*i+3]) for i in range(rounds)] if rounds>0 else []
        print(w,label,"k",k,"eligible",sum(x.bit_count()>k for x in m),
              "rounds (vertices removed, edges removed, vertices left)",history,
              "status",("exhausted" if history and history[-1][2]==0 else "unresolved"),
              "sec",round(monotonic()-start,2),flush=True)
    start=monotonic()
    for w in (10,9):
        q=16-w
        check(w,16,[0]+[W(r,q-1) for r in range(1,w)],
              [0]+[W(r,q) for r in range(1,w)])
    for w in (10,9):
        s=[0]+[(r+1)<<r for r in range(1,w)]
        check(w,"limit",s,[4*x for x in s])
    for w in (10,9):
        S,F=profiles(w)
        for j in range(1,w-1):
            if monotonic()-start>235:
                print("Remaining coefficient tests deferred",w,j,flush=True)
                break
            check(w,("t-degree",j),[v[j] for v in S],[v[j] for v in F],3)
```

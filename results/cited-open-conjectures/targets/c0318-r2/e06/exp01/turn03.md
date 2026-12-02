```python
from functools import cache, reduce
from math import comb, gcd
from collections import Counter
import ctypes as ct
import os, shutil, subprocess, tempfile, time

def C(r):
    return comb(2*r,r)//(r+1)

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def IE(m,t):
    return sum((-1)**j*comb(t-j,j)*C(m+t-1-j) for j in range(t//2+1))

def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a-=b

def setup(k):
    ch=[(i,j) for i in range(k) for j in range(i+2,k)]
    cb={c:1<<h for h,c in enumerate(ch)}
    @cache
    def gen(i,j):
        if j-i<=1: return (0,)
        return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                     for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
    R=gen(0,k)
    assert len(set(R))==len(R)==C(k-1)
    t=lambda a:k-1-a.bit_count()
    H=Counter(map(t,R))
    S=Counter(t(a) for a in R if a&cb[0,2])
    for m in set(range(1,21))|{31,100}:
        F={i:W(m,i) for i in H}
        assert all(w==IE(m,i) for i,w in F.items())
        assert sum(H[i]*F[i] for i in H)==C(m+k-2)
        assert sum(S[i]*F[i] for i in S)==C(m+k-3)
    assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
    for i in range(k-2):
        assert Counter(t(a) for a in R if a&cb[i,i+2])==S
    A=[a for a in R if a.bit_count()>=2]
    inc=[bytearray((len(A)+7)//8) for _ in ch]
    for i,a in enumerate(A):
        for h in bits(a):
            inc[h][i//8]|=1<<(i%8)
    inc=[int.from_bytes(b,"little") for b in inc]
    def degree(a):
        u=0
        for h in bits(a): u|=inc[h]
        return u.bit_count()
    A.sort(key=lambda a:(-degree(a),a))
    return ch,A,[t(a) for a in A],S

# A bin stores pairwise chord-disjoint traces. A vertex of weight w must
# occupy w distinct bins. Only vertices not fully packed can be branching pivots.
cpp=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <vector>
#include <numeric>
using namespace std;
using U=uint64_t;
struct V { U a,b; int w,d,h[18]; };
using Clock=chrono::steady_clock;
static vector<V> vs;
static int nch,*ans,alen,rootleft;
static long long nodes,puts;
static Clock::time_point endt;
static vector<int> path;
static int go(const vector<int>& P,int B) {
    ++nodes;
    if(Clock::now()>endt) return -1;
    if(B<0) {
        alen=path.size(); copy(path.begin(),path.end(),ans); return 1;
    }
    long long total=0;
    for(int i:P) total+=vs[i].w;
    if(total<=B) return 0;
    int L=(B+63)/64;
    U last=(B%64)?((U(1)<<(B%64))-1):~U(0);
    vector<int> bad;
    vector<char> mark(P.size(),0);
    {
        vector<U> used(size_t(nch)*L,0);
        vector<int> first(nch,0);
        for(int p=0;p<(int)P.size();p++) {
            if((p&255)==0 && Clock::now()>endt) return -1;
            const V& v=vs[P[p]];
            int left=v.w, j=0;
            for(int z=0;z<v.d;z++) j=max(j,first[v.h[z]]);
            for(;j<L && left;j++) {
                U f=(j+1==L)?last:~U(0);
                for(int z=0;z<v.d && f;z++)
                    f &= ~used[size_t(v.h[z])*L+j];
                if(!f) continue;
                int nf=__builtin_popcountll(f);
                if(nf>left) {
                    U r=f;
                    for(int z=0;z<left;z++) r&=r-1;
                    f^=r; nf=left;
                }
                for(int z=0;z<v.d;z++)
                    used[size_t(v.h[z])*L+j]|=f;
                left-=nf;
            }
            for(int z=0;z<v.d;z++) {
                int h=v.h[z],&s=first[h];
                while(s<L && used[size_t(h)*L+s]==~U(0)) ++s;
            }
            if(left) { bad.push_back(p); mark[p]=1; }
        }
        puts+=P.size();
    }
    if(path.empty()) rootleft=bad.size();
    for(auto it=bad.rbegin();it!=bad.rend();++it) {
        int p=*it, i=P[p];
        const V& x=vs[i];
        vector<int> Q;
        for(int q=0;q<(int)P.size();q++) {
            if(q>=p && mark[q]) continue;
            const V& y=vs[P[q]];
            if((x.a&y.a)||(x.b&y.b)) Q.push_back(P[q]);
        }
        path.push_back(i);
        int r=go(Q,B-x.w);
        path.pop_back();
        if(r) return r;
    }
    return 0;
}
extern "C" int decide(int N,int H,const U* a,const U* b,const int* w,int B,double sec,
                     int* out,long long* stats) {
    vs.clear(); vs.resize(N); nch=H; ans=out; alen=0; rootleft=-1;
    nodes=0; puts=0; path.clear();
    endt=Clock::now()+chrono::milliseconds((long long)(1000*sec));
    vector<int> P;
    for(int i=0;i<N;i++) {
        V &v=vs[i]; v.a=a[i]; v.b=b[i]; v.w=w[i]; v.d=0;
        for(U x=a[i];x;x&=x-1) v.h[v.d++]=__builtin_ctzll(x);
        for(U x=b[i];x;x&=x-1) v.h[v.d++]=64+__builtin_ctzll(x);
        if(w[i]) P.push_back(i);
    }
    int r=go(P,B);
    stats[0]=nodes;stats[1]=puts;stats[2]=rootleft;stats[3]=alen;
    return r;
}
'''.replace('puts','placements')

def test(lib,k,end):
    ch,A,ts,S=setup(k)
    N=len(A)
    ui=ct.c_uint64
    ai=(ui*N)(*(a&((1<<64)-1) for a in A))
    bi=(ui*N)(*(a>>64 for a in A))
    ans=(ct.c_int*N)()
    stats=(ct.c_longlong*4)()
    m0=15-k
    print("k",k,"nonempty",C(k-1)-1,"nonsingleton",N,"ear histogram",sorted(S.items()),flush=True)
    # W(m,t)/W(m0,t) is nondecreasing in t for m>=m0: the
    # adjacent-t ratio of W is (t+2)(2m+t-1)/((t+1)(m+t+1)).
    # Thus bounds on the W(m0,t)-weighted tails imply all finite bounds.
    jobs=[("n15-tail"+str(q),q,False) for q in range(k-2,0,-1)]
    jobs.insert(1,("limit",1,True))
    passed=set()
    for tag,q,lim in jobs:
        s=time.monotonic()
        if end-s<1: break
        f={t:((t+1)*2**t if lim else W(m0,t)) if t>=q else 0 for t in S}
        g=reduce(gcd,f.values())
        bound=sum(S[t]*v for t,v in f.items())
        assert not lim or bound==4**(k-2)
        assert lim or q!=1 or bound==C(12)
        w=(ct.c_int*N)(*(f[t]//g for t in ts))
        # The singleton case is already bounded, including for every tail.
        cap=min(end-s,45 if lim else (80 if q<=2 else 28))
        r=lib.decide(N,len(ch),ai,bi,w,bound//g,ct.c_double(cap),ans,stats)
        print(k,tag,{-1:"TIMEOUT",0:"EXACT",1:"EXCESS"}[r],"bound",bound,
              "nodes,placements,root-unpacked",list(stats)[:3],"s",round(time.monotonic()-s,3),flush=True)
        if r==0 and not lim: passed.add(q)
        if r==1:
            I=list(ans[:stats[3]])
            assert all(A[i]&A[j] for h,i in enumerate(I) for j in I[:h])
            hh=Counter(ts[i] for i in I)
            assert sum(hh[t]*f[t] for t in hh)>bound
            print("excess objective histogram",sorted(hh.items()),flush=True)
            for n in list(range(15,401))+[k+2**j for j in range(9,17)]:
                val=sum(d*W(n-k,t) for t,d in hh.items())
                if val>C(n-3):
                    print("COUNTEREXAMPLE k,n,size,star",k,n,val,C(n-3),
                          [[ch[h] for h in bits(A[i])] for i in I],flush=True)
                    return True
    if len(passed)==k-2: print("CERTIFIED ALL n>=15 AND LIMIT",k,flush=True)
    return False

end=time.monotonic()+274
cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No native compiler; use Python bitset packing next.")
else:
    with tempfile.TemporaryDirectory() as td:
        src=os.path.join(td,"bins.cpp"); so=os.path.join(td,"bins.so")
        with open(src,"w") as f: f.write(cpp)
        subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",src,"-o",so],check=True)
        lib=ct.CDLL(so)
        for k in (12,13):
            if time.monotonic()>end-10 or test(lib,k,end): break
```

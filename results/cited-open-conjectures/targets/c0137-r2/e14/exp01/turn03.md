```python
import ctypes as ct
import pickle
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import numpy as np
import sympy as sp

start = time.monotonic()

@cache
def fac(n):
    return tuple(sp.factorint(n).items())

@cache
def phi(n):
    return prod((p-1)*p**(a-1) for p,a in fac(n))

def indices(T):
    ps = list(sp.primerange(2, 2*T+2))
    ans = set()
    def f(n,D,w,i):
        for j in range(i,len(ps)):
            p = ps[j]
            m,d = n*p,D*(p-1)
            if 2*d >= T << (w+1):
                break
            while 2*d < T << (w+1):
                ans.add(m)
                f(m,d,w+1,j+1)
                m,d = m*p,d*p
    f(1,1,0,0)
    return ans

@cache
def terms(n):
    a = [(n,1)]
    for p,_ in fac(n):
        a += [(d//p,-s) for d,s in a]
    return a

@cache
def poly(n):
    if n == 1:
        return (-1,1)
    D = phi(n)
    v = [1]+[0]*D
    for d,s in terms(n):
        if s == 1:
            for i in range(D,d-1,-1):
                v[i] -= v[i-d]
        else:
            for i in range(d,D+1):
                v[i] += v[i-d]
    return tuple(v)

@cache
def at2(n):
    a = terms(n)
    q,r = divmod(prod((1<<d)-1 for d,s in a if s==1),
                 prod((1<<d)-1 for d,s in a if s==-1))
    assert not r
    return q

K = (1,2,3,4,6)
def nodes(v):
    out = [(sum(v),0),(sum(v[::2])-sum(v[1::2]),0)]
    for k,t in ((3,-1),(4,0),(6,1)):
        a,b,A,B = 1,0,0,0
        for r in range(k):
            c = sum(v[r::k])
            A,B = A+c*a,B+c*b
            a,b = -b,a+t*b
        out.append((A,B))
    return out

@cache
def divs(delta):
    return tuple(d for d in sp.divisors(delta) if d not in K)

@lru_cache(maxsize=40000)
def proj(n,d):
    v = poly(n)
    a = [sum(v[i::d]) for i in range(d)]
    for p,_ in fac(d):
        t = d//p
        a = [u-b for u,b in zip(a,a[-t:]+a[:-t])]
    return tuple(a)

small,wide = indices(194),indices(420)
extra = set()
for m in wide:
    for p,a in fac(m):
        n = m
        for _ in range(a):
            n //= p
            if n>1 and not (m in small and n in small):
                extra.add((n,m))
J = small | {j for pair in extra for j in pair}
V = {j:nodes(poly(j)) for j in J}
neg = {j:[(-a,-b) for a,b in v] for j,v in V.items()}
bad = {}
for j,v in V.items():
    norms = [abs(v[0][0]),abs(v[1][0])]
    norms += [a*a+t*a*b+b*b for (a,b),t in zip(v[2:],(-1,0,1))]
    bad[j] = sum((u!=1)<<i for i,u in enumerate(norms))

byC = defaultdict(list)
low = 0
for pairs in (combinations(sorted(small),2),sorted(extra)):
    for n,m in pairs:
        delta = abs(phi(n)-phi(m))
        if not delta:
            continue
        van = sum((a==b)<<i for i,(a,b) in enumerate(zip(V[n],neg[m])))
        if (bad[n]|bad[m]|van).bit_count()<2:
            continue
        ds = [k for i,k in enumerate(K) if van>>i&1]
        s = at2(n)+at2(m)
        for d in divs(delta):
            if s%at2(d)==0 and all(a==-b for a,b in zip(proj(n,d),proj(m,d))):
                ds.append(d)
        C = tuple(sorted(ds))
        if max(phi(n),phi(m))-sum(phi(d) for d in C)<=8:
            low += 1
        else:
            byC[C].append((n,m))
assert low+sum(map(len,byC.values()))==160611

def bits(v):
    return int.from_bytes(np.packbits(np.array(v,dtype=np.int64).astype(np.uint8)&1,
                                      bitorder="little").tobytes(),"little")

def div2(a,c):
    if c==1:
        return a,0
    q,d = 0,c.bit_length()
    while a.bit_length()>=d:
        k = a.bit_length()-d
        q |= 1<<k
        a ^= c<<k
    return q,a

P = {j:bits(poly(j)) for j in J}
D = max(a.bit_length() for a in P.values())
masks = []
for g in range(257,512,2):
    a = bytearray(D)
    r = 1
    for i in range(D):
        a[i] = r
        r = (r<<1) ^ (g if r&128 else 0)
    a = np.frombuffer(a,dtype=np.uint8)
    masks.append(tuple(int.from_bytes(np.packbits((a>>b)&1,bitorder="little").tobytes(),
                                       "little") for b in range(8)))

@cache
def residues(q):
    return bytes(sum(((q&s).bit_count()&1)<<b for b,s in enumerate(ms)) for ms in masks)

# For fixed F mod 2 and H=(S/C)/F mod 2, every correction is determined
# by U*H = ((S/C) rem F)/2^t mod (2,F), with deg U<8 and U(0)=0.
source = r'''
#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
using W=uint32_t;
using A=std::array<W,8>;
static int calls, cap, status;
static int bounds[]={1,16,112,448,1120,1792,1792,1024};
static std::vector<W> R;
static std::vector<int> va,vb;
static std::array<std::vector<int>,256> sol;
static int lastF[9];
static int modg(int a,int g){
    while(a>=256) a^=g<<(__builtin_clz(g)-__builtin_clz(a));
    return a;
}
static void divisors(std::vector<int>& v,int a){
    v.clear();
    for(int k=1;k<=a/k;k++) if(a%k==0)
        for(int d:{k,a/k}) {v.push_back(d);v.push_back(-d);}
}
static bool possible(const std::vector<int>& v,W s,W mask){
    for(int d:v) if(!((s-(W)d)&mask)) return true;
    return false;
}
static void walk(const A& f,int t){
    if(status) return;
    W M=1u<<t, mask=M-1, s=1, z=1;
    for(int j=0;j<8;j++){
        W a=f[j];
        if(std::min(a,M-a)>(W)bounds[j]) return;
        s+=a;
        z+=(j&1)?-a:a;
    }
    if(!possible(va,s,mask)||!possible(vb,z,mask)) return;
    if(++calls>cap){ status=1; return; }
    A r{};
    for(auto it=R.rbegin();it!=R.rend();++it){
        W b=r[7];
        for(int j=7;j;j--) r[j]=r[j-1]-b*f[j];
        r[0]=*it-b;
    }
    int E=0;
    for(int j=0;j<8;j++){
        if(r[j]&mask) std::abort();
        E|=((r[j]>>t)&1)<<j;
    }
    if(t==12){
        // A 4096-adic candidate is not a certificate. Pass it to Python.
        for(int j=0;j<8;j++) lastF[j]=f[j]>=2048?(int)f[j]-4096:(int)f[j];
        lastF[8]=1;
        status=2;
        return;
    }
    for(int u:sol[E]){
        A h=f;
        for(int j=1;j<8;j++) h[j]+=M*((u>>j)&1);
        walk(h,t+1);
        if(status) return;
    }
}
extern "C" int check(const W* a,int da,const W* b,int db,const W* c,int dc,
                     uint64_t lo,uint64_t hi,int at1,int atm1,int limit,int* out){
    std::vector<W> v(std::max(da,db)+1,0);
    for(int i=0;i<=da;i++) v[i]+=a[i];
    for(int i=0;i<=db;i++) v[i]+=b[i];
    if(dc){
        std::vector<int> nz;
        for(int j=0;j<dc;j++) if(c[j]) nz.push_back(j);
        for(int i=(int)v.size()-1;i>=dc;i--){
            W q=v[i];
            for(int j:nz) v[i-dc+j]-=q*c[j];
        }
        for(int j=0;j<dc;j++) if(v[j]) std::abort();
    }
    R.assign(v.begin()+dc,v.end());
    if(R[0]!=2||R.back()!=1||at1==0||atm1==0) std::abort();
    divisors(va,std::abs(at1)); divisors(vb,std::abs(atm1));
    calls=0;cap=limit;status=0;
    for(int i=0;i<128&&!status;i++){
        if(!(((i<64?lo:hi)>>(i%64))&1)) continue;
        int g=257+2*i,g2=0,r=0;
        for(int j=0;j<=8;j++) g2|=((g>>j)&1)<<(2*j);
        for(auto it=R.rbegin();it!=R.rend();++it){
            r=(r<<1)|(*it&1);
            if(r>>16)r^=g2;
        }
        int H=0;
        for(int j=7;j>=0;j--) if(r&(256<<j)){H|=1<<j;r^=g<<j;}
        if(r) std::abort();
        for(auto& x:sol)x.clear();
        int mul[8];mul[0]=H;
        for(int j=1;j<8;j++)mul[j]=modg(mul[j-1]<<1,g);
        for(int u=0;u<256;u+=2){
            int h=0;
            for(int j=1;j<8;j++)if(u&(1<<j))h^=mul[j];
            sol[h].push_back(u);
        }
        A f{};
        for(int j=0;j<8;j++) f[j]=(g>>j)&1;
        walk(f,1);
    }
    out[0]=calls;
    if(status==2)std::copy(lastF,lastF+9,out+1);
    return status;
}
'''

hist,steps = Counter(),Counter()
deferred,first_lifts = [],[]
calls = 0
def arr(v):
    return np.array(v,dtype=np.int64).astype(np.uint32)

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/"lift.cc").write_text(source)
    subprocess.run([shutil.which("g++") or "c++","-shared","-fPIC","-O3","-march=native",
                    "-std=c++17",str(path/"lift.cc"),"-o",str(path/"lift.so")],check=True)
    lib = ct.CDLL(str(path/"lift.so"))
    ptr = ct.POINTER(ct.c_uint32)
    iptr = ct.POINTER(ct.c_int)
    lib.check.argtypes = [ptr,ct.c_int,ptr,ct.c_int,ptr,ct.c_int,ct.c_uint64,ct.c_uint64,
                          ct.c_int,ct.c_int,ct.c_int,iptr]
    pol = {j:arr(poly(j)) for j in J}
    pp = {j:v.ctypes.data_as(ptr) for j,v in pol.items()}
    out = (ct.c_int*10)()
    for C,pairs in byC.items():
        cc = np.array([1],dtype=np.int64)
        for k in C:
            cc = np.convolve(cc,np.array(poly(k),dtype=np.int64))
        c = bits(cc)
        ca = cc.astype(np.uint32)
        cp = ca.ctypes.data_as(ptr)
        js = sorted({j for pair in pairs for j in pair})
        ix = {j:i for i,j in enumerate(js)}
        qr = [div2(P[j],c) for j in js]
        vs = np.frombuffer(b"".join(residues(q) for q,r in qr),dtype=np.uint8).reshape(-1,128)
        for t in range(0,len(pairs),2048):
            batch = pairs[t:t+2048]
            u,w = zip(*[(ix[n],ix[m]) for n,m in batch])
            assert all(qr[i][1]==qr[j][1] for i,j in zip(u,w))
            hits = np.packbits(vs[list(u)]==vs[list(w)],axis=1,bitorder="little")
            for (n,m),hh in zip(batch,hits):
                mask = int.from_bytes(hh.tobytes(),"little")
                hist[mask.bit_count()] += 1
                if not mask:
                    continue
                code = lib.check(pp[n],phi(n),pp[m],phi(m),cp,len(cc)-1,
                                 mask&((1<<64)-1),mask>>64,
                                 V[n][0][0]+V[m][0][0],V[n][1][0]+V[m][1][0],1200,out)
                calls += out[0]
                steps[code] += 1
                if code==1:
                    deferred.append((n,m,C))
                elif code==2:
                    F = tuple(out[1:])
                    first_lifts.append((n,m,C,F))
                    # Exact division of S by C*F, without relying on the lift.
                    f = [int(x) for x in np.convolve(np.array(cc,dtype=object),
                                                       np.array(F,dtype=object))]
                    p = [0]*(max(phi(n),phi(m))+1)
                    for j in (n,m):
                        for i,a in enumerate(poly(j)):
                            p[i]+=a
                    q = [0]*(len(p)-len(f)+1)
                    for i in range(len(q)-1,-1,-1):
                        q[i]=p[i+len(f)-1]
                        if q[i]:
                            for j,a in enumerate(f):
                                p[i+j]-=q[i]*a
                    if not any(p):
                        assert len(q)>1
                        print("EXACT HIT: n,m,C,F,Q ascending:",n,m,C,F,q,flush=True)

print("eligible 160611; residual degree <=8:",low,"mod 2 excluded:",hist[0],
      "mod 2 survivors:",sum(steps.values()),"mod 2 incidences:",sum(k*v for k,v in hist.items()))
print("2-adic exhausted / capped / reached modulus 4096:",[steps[i] for i in range(3)],
      "Horner remainders:",calls)
print("first capped:",deferred[:12],"first modulus-4096 lifts:",first_lifts[:12])
print("seconds:",round(time.monotonic()-start,2))
```

```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import ctypes, json, os, platform, random, shutil, subprocess, tempfile, time
import numpy as np

saved = Path("/tmp/orbit5-j93xio97/invariants.npz")
work = saved.parent if saved.is_file() else Path(tempfile.mkdtemp(prefix="orbit5-ranks-"))
engine = work / "rank_engine.py"

engine.write_text(r'''
from itertools import combinations
from collections import Counter
from functools import lru_cache
import ctypes, random
import numpy as np

E = [1]
for _ in range(14):
    v = E[-1] << 1
    E.append(v ^ (19 if v & 16 else 0))
L = {v:i for i,v in enumerate(E)}
M = [[E[(L[a]+L[b])%15] if a and b else 0 for b in range(16)] for a in range(16)]
expand = [sum(((v>>i)&1)<<(2*i) for i in range(8)).to_bytes(2,'little') for v in range(256)]

def polygcd(a,b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b = b,a
    return a

@lru_cache(None)
class Field:
    def __init__(self,n):
        self.n = n
        self.mask = (1<<n)-1
        self.rng = random.Random(738458+n)
        for t in range(3,1<<20,2):
            if t.bit_count() not in (2,4): continue
            self.tail = t
            self.bits = [i for i in range(t.bit_length()) if t>>i&1]
            self.mod = (1<<n)|t
            a = 2
            for i in range(1,n+1):
                a = self.sq(a)
                if i<=n//2 and (i<=12 or n%i==0) and polygcd(a^2,self.mod)!=1:
                    break
            else:
                if a==2: break
        else: raise RuntimeError(("no binary modulus",n))
        for _ in range(100):
            b = self.power(self.rng.randrange(1,self.mask+1),self.mask//15)
            if self.power(b,3)==1 or self.power(b,5)==1: continue
            for j in (1,2,4,7,8,11,13,14):
                a = self.power(b,j)
                if self.sq(self.sq(a)) ^ a ^ 1 == 0: break
            else: continue
            break
        else: raise RuntimeError("no embedding")
        self.embed = [0]*16
        b = 1
        for c in E:
            self.embed[c] = b
            b = self.mul(b,a)
        assert b==1 and len(set(self.embed))==16

    def red(self,v):
        while v>>self.n:
            h,v = v>>self.n,v&self.mask
            for i in self.bits: v ^= h<<i
        return v

    def sq(self,a):
        return self.red(int.from_bytes(b''.join(expand[x] for x in
            a.to_bytes((a.bit_length()+7)//8,'little')),'little'))

    def mul(self,a,b):
        if not a or not b: return 0
        if a==1: return b
        if b==1: return a
        if a.bit_length()<b.bit_length(): a,b=b,a
        u = [0,a,a<<1,a^(a<<1)]
        u += [v^(a<<2) for v in u]
        u += [v^(a<<3) for v in u]
        d = b.to_bytes((b.bit_length()+7)//8,'big')
        v = 0
        for x in d: v = (v<<8) ^ (u[x>>4]<<4) ^ u[x&15]
        return self.red(v)

    def power(self,a,e):
        b=1
        while e:
            if e&1: b=self.mul(b,a)
            e >>= 1
            if e: a=self.sq(a)
        return b

    def inv(self,a):
        u,v,x,y = a,self.mod,1,0
        assert u
        while u!=1:
            j=u.bit_length()-v.bit_length()
            if j<0: u,v,x,y,j=v,u,y,x,-j
            u ^= v<<j
            x ^= y<<j
        return self.red(x)

def trim(a):
    while a and not a[-1]: a.pop()
    return a

def divide(f,g,K):
    f=trim(f.copy())
    q=[0]*max(0,len(f)-len(g)+1)
    assert g[-1]==1
    while len(f)>=len(g):
        j=len(f)-len(g)
        c=q[j]=f.pop()
        for i,b in enumerate(g[:-1]): f[i+j]^=K.mul(b,c)
        trim(f)
    return q,f

def gcd(f,g,K):
    g=trim(g.copy())
    while g:
        a=K.inv(g[-1])
        g=[K.mul(x,a) for x in g]
        f,g=g,divide(f,g,K)[1]
    return f

def roots(g,K):
    # Precompute T^(2^i) mod g over F16; each random absolute trace
    # then needs only scalar combinations of these short polynomials.
    n=K.n
    powers=[]
    f=[0,1]+[0]*14
    for _ in range(n):
        powers.append(f)
        v=[0]*31
        v[::2]=[M[a][a] for a in f]
        for j in range(30,15,-1):
            if v[j]:
                c=v[j]
                for i,b in enumerate(g[:-1]): v[j-16+i]^=M[b][c]
        f=v[:16]
    assert f==powers[0]
    factors=[[K.embed[v] for v in g]]
    for _ in range(128):
        if all(len(h)==2 for h in factors): break
        a=K.rng.randrange(1,1<<n)
        tr=[0]*16
        for f in powers:
            table=[0,a]
            for i in (2,4,8):
                b=K.mul(a,K.embed[i])
                table += [x^b for x in table]
            for i,c in enumerate(f): tr[i]^=table[c]
            a=K.sq(a)
        new=[]
        for h in factors:
            if len(h)==2: new.append(h); continue
            u=gcd(h,tr,K)
            if len(u) in (1,len(h)): new.append(h); continue
            v,rem=divide(h,u,K)
            assert not rem
            new.extend((u,v))
        factors=new
    assert len(factors)==16
    return sorted(h[0] for h in factors)

def runhost(deg,g,B,so):
    K=Field(4*int(deg))
    g=list(map(int,g))
    rr=roots(g,K)
    perm=[]
    N=(K.n+63)//64
    tab=np.empty((5,16,14,N),dtype=np.uint64)
    for i,r in enumerate(rr):
        r16=r
        for _ in range(4): r16=K.sq(r16)
        perm.append(rr.index(r16))
        powers=[[K.embed[c] for c in range(16)]]
        for j in range(16):
            p=K.mul(r,powers[-1][1])
            powers.append([K.mul(p,c) for c in K.embed])
        y=0
        for j,c in enumerate(g): y ^= powers[j][c]
        assert not y
        for w,block in enumerate(B):
            for j,coeffs in enumerate(block):
                a=0
                for d,c in enumerate(coeffs): a ^= powers[d][c]
                for k in range(N): tab[w,i,j,k]=(a>>(64*k))&((1<<64)-1)
    # Frobenius permutes rows and raises all entries to the 16th power,
    # hence it preserves every individual block rank.
    seen=set()
    masks=[]
    mult=[]
    for ix in combinations(range(16),7):
        a=sum(1<<j for j in ix)
        if a in seen: continue
        masks.append(a)
        n=0
        while a not in seen:
            seen.add(a)
            a=sum(1<<perm[j] for j in range(16) if a>>j&1)
            n+=1
        assert a==masks[-1]
        mult.append(n)
    assert sum(mult)==11440
    masks=np.array(masks,dtype=np.uint16)
    out=np.empty((len(masks),5),dtype=np.uint8)
    so.ranks(K.n,K.tail,len(masks),ctypes.c_void_p(tab.ctypes.data),
             ctypes.c_void_p(masks.ctypes.data),ctypes.c_void_p(out.ctypes.data))
    assert np.all((out>=1)&(out<=7))
    sums=out.sum(axis=1)
    hist=Counter()
    for a,b in zip(sums,mult): hist[int(a)]+=b
    best=int(sums.argmin())
    return dict(hist=dict(sorted(hist.items())),minr=out[best].tolist(),
                mask=int(masks[best]),rootlist=[hex(r) for r in rr],
                binary_mod=hex(K.mod),embed_t=hex(K.embed[2]),nreps=len(masks))
''')

cpp = work / "orbit_rank.cpp"
cpp.write_text(r'''
#include <array>
#include <cstdint>
#include <cstring>
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif
using U=uint64_t;
using D=__uint128_t;
inline D cm(U a,U b){
#if defined(__PCLMUL__)
    __m128i c=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
    D p; std::memcpy(&p,&c,16);return p;
#else
    D p=0;while(b){int j=__builtin_ctzll(b);p^=D(a)<<j;b&=b-1;}return p;
#endif
}
template<int N> using W=std::array<U,N>;
template<int N> struct Engine{
    int n; U t,last;
    W<N> mul(const W<N>&a,const W<N>&b){
        if constexpr(N==1){
            D p=cm(a[0],b[0]); while(p>>n)p=(U(p)&last)^cm(U(p>>n),t);
            return {U(p)};
        }else{
            U z[2*N+2]={};
            for(int i=0;i<N;i++)for(int j=0;j<N;j++){
                D p=cm(a[i],b[j]);z[i+j]^=U(p);z[i+j+1]^=U(p>>64);
            }
            U u[N+2]={};for(int i=0;i<N;i++)u[i]=z[i];u[N-1]&=last;
            int k=n/64,s=n%64;
            for(int j=0;j<N;j++){
                U q=s?((z[k+j]>>s)|(z[k+j+1]<<(64-s))):z[k+j];
                D p=cm(q,t);u[j]^=U(p);u[j+1]^=U(p>>64);
            }
            U q=s?((u[k]>>s)|(u[k+1]<<(64-s))):u[k];
            D p=cm(q,t);u[0]^=U(p);u[1]^=U(p>>64);u[N-1]&=last;
            W<N> r;for(int i=0;i<N;i++)r[i]=u[i];return r;
        }
    }
    int rank(const U*tab,const int*ix){
        W<N> P[7][7],c[7],zero{};int used=0,r=0;
        for(int j=0;j<14;j++){
            for(int i=0;i<7;i++)std::memcpy(c[i].data(),tab+(ix[i]*14+j)*N,sizeof(U)*N);
            for(int i=0;i<7;i++)if(c[i]!=zero){
                if(!(used>>i&1)){
                    if(++r==7)return r;
                    used|=1<<i;for(int k=i;k<7;k++)P[i][k]=c[k];break;
                }
                for(int k=i+1;k<7;k++){
                    auto a=mul(c[k],P[i][i]),b=mul(P[i][k],c[i]);
                    for(int l=0;l<N;l++)c[k][l]=a[l]^b[l];
                }
            }
        }
        return r;
    }
    void run(int cnt,const U*tab,const uint16_t*m,uint8_t*out){
        for(int z=0;z<cnt;z++){
            int ix[7],l=0;
            for(int i=0;i<16;i++)if(m[z]>>i&1)ix[l++]=i;
            for(int w=0;w<5;w++)*out++=rank(tab+w*16*14*N,ix);
        }
    }
};
extern "C" void ranks(int n,int t,int count,const U*tab,const uint16_t*m,uint8_t*out){
    U last=n%64?((U(1)<<(n%64))-1):~U(0);
#define CASE(N) case N: Engine<N>{n,U(t),last}.run(count,tab,m,out);break;
    switch((n+63)/64){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8) CASE(9)}
}
''')
lib = work / "orbit_rank.so"
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([compiler,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                str(cpp),"-o",str(lib)],check=True)
exec(engine.read_text())
so=ctypes.CDLL(str(lib))
so.ranks.restype=None
if saved.is_file():
    data=np.load(saved)
    jobs=list(zip(data["params"],data["deg"],data["g"],data["B"]))
else:
    g=[7,1,0,0,6,7,1,1,0,0,6,6,1,0,0,1,1]
    s="""10000000000000000 06076177061160166 01777717601006060 01616760076116700 01601016176707760 01077110001707167 00771106611066166 06611110776017011 06066670167060706 01601000071600766 01000706107760666 07016060607171670 00070007110611711 07777661110017176
01000000000000000 07717001006606167 00600061667670170 01007101106660010 00177771760100606 00761107076176160 00166067717166000 00161676007611670 00160101617670776 06607676700067711 01677606061670610 06076007700601610 06166716671671070 07777607117076766
06611110776017011 01000000000000000 06016600700011067 07717001006606167 00600061667670170 00717161771601010 06601070110011767 01007101106660010 00177771760100606 00761107076176160 00166067717166000 01077611166706171 07661667171076611 07160011007717716
01616760076116700 06611110776017011 06066670167060706 01000000000000000 06016600700011067 07070170161077670 06600060070101676 07717001006606167 00600061667670170 00717161771601010 06601070110011767 07711176710667111 00017007010177611 00600116660700117
06076177061160166 01616760076116700 01601016176707760 06611110776017011 06066670167060706 01601000071600766 01000706107760666 01000000000000000 06016600700011067 07070170161077670 06600060070101676 06107017767666101 06676767776066001 00707671116001000"""
    B=np.array([[[int(c,16) for c in word] for word in line.split()] for line in s.splitlines()])
    jobs=[((1,6,6,7),6,g,B)]
start=time.monotonic()
done=[]
total=Counter()
print("engine directory:",work,"saved hosts available:",len(jobs),flush=True)
for p,deg,g,B in jobs:
    if time.monotonic()-start>233: break
    ans=runhost(deg,g,B,so)
    ans.update(param=list(map(int,p)),deg=int(deg))
    done.append(ans)
    total.update(ans["hist"])
    if len(done)<=5 or min(ans["hist"])<34 or len(done)%20==0:
        print("host",ans["param"],"extension",int(deg),"subsets by quartic rank",
              ans["hist"],"Frobenius classes",ans["nreps"],flush=True)
    if min(ans["hist"])<=30:
        print("CANDIDATE:",ans,flush=True)
        break
(work/"results.json").write_text(json.dumps(done))
print("completed",len(done),"of",len(jobs),"aggregate:",dict(sorted(total.items())),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```

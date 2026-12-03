```python
from collections import Counter
from functools import cache
from itertools import accumulate, groupby
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess
import time
import numpy as np

# Reconstruct and certify in the SAME run; no previous sandbox files are needed.
FIRST, LAST = 0, 208
start = time.monotonic()

@cache
def parts(n, cap=16):
    return ((),) if not n else tuple((i,) + v for i in range(min(n, cap), 0, -1)
                                      for v in parts(n-i, i))

@cache
def targets(u):
    sums = tuple(accumulate(u + (0,)*16))
    return tuple(v for v in parts(sum(u))
                 if all(x <= y for x, y in zip(accumulate(v), sums)))

@cache
def strips(v, r):
    groups = [(a, len(list(g))) for a, g in groupby(v)]
    def walk(i, k, p):
        if i == len(groups):
            yield p + (1,)*k
            return
        a, c = groups[i]
        for j in range(min(c, k)+1):
            yield from walk(i+1, k-j, p+(a+1,)*j+(a,)*(c-j))
    return tuple(walk(0, r, ()))

@cache
def choose(u):
    candidates = []
    for r in range(1, len(u)+1):
        if r < len(u) and u[r-1] == u[r]:
            continue
        v = tuple(a-(i<r) for i,a in enumerate(u) if a-(i<r))
        zz = tuple(z for z in strips(v, r) if z != u)
        candidates.append((sum(len(targets(z)) for z in zz), r, v, zz))
    return min(candidates)[1:]

@cache
def db(u):
    return sum(comb(a, 2) for a in u), sum(i*a for i,a in enumerate(u, 1))

@cache
def leg(u, i, j):
    return sum(a > j for a in u[i+1:])

@cache
def cfac(u):
    return Counter((a-j-1, leg(u, i, j)+1) for i,a in enumerate(u) for j in range(a))

def pieri(v, z):
    changed = {i for i in range(len(z)) if i >= len(v) or v[i] != z[i]}
    cols = {z[i]-1 for i in changed}
    fac = Counter()
    for i, a in enumerate(v):
        if i not in changed:
            for j in cols:
                if j < a:
                    arm = a-j-1
                    for y, e in ((z, 1), (v, -1)):
                        L = leg(y, i, j)
                        fac[arm, L+1] += e
                        fac[arm+1, L] -= e
    return fac

sources = tuple(u for u in reversed(parts(16)) if u[0]>2 and len(u)>1 and u[1]>1)
assert len(sources) == 208
wanted = set(sources[FIRST:LAST])
needed = wanted.copy()
refs = Counter()
for n in range(16, 0, -1):
    for u in parts(n):
        if u in needed:
            _, v, zz = choose(u)
            needed.update((v, *zz))
            refs.update((v, *zz))
assert 2**128 > 2 * 2**16 * factorial(16)**2

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <limits>
#include <vector>
using U=unsigned __int128;
using I=int64_t;
using V=uint64_t;
extern "C" void term(U* out,const I* src,int ns,int sa,int sb,int A,int B,
                     const int* offsets,const int* ids,int nf,const int* factors,int sign){
    std::vector<U> v(A*B);
    for(int k=0;k<ns;k++){
        if(offsets[k]==offsets[k+1]) continue;
        std::fill(v.begin(),v.end(),0);
        const I* f=src+(size_t)k*sa*sb;
        for(int b=0;b<std::min(sb,B);b++) for(int a=0;a<std::min(sa,A);a++)
            v[b*A+a]=(U)f[b*sa+a];
        for(int j=0;j<nf;j++){
            int a=factors[3*j],b=factors[3*j+1],e=factors[3*j+2],delta=b*A+a;
            if(a>=A||b>=B) continue;
            for(int l=0;l<e;l++) for(int y=B-1;y>=b;y--)
                for(int i=y*A+A-1, end=y*A+a;i>=end;i--) v[i]-=v[i-delta];
            for(int l=0;l< -e;l++) for(int y=b;y<B;y++)
                for(int i=y*A+a,end=y*A+A;i<end;i++) v[i]+=v[i-delta];
        }
        for(int j=offsets[k];j<offsets[k+1];j++){
            U* o=out+(size_t)ids[j]*A*B;
            if(sign==1) for(int i=0;i<A*B;i++) o[i]+=v[i];
            else for(int i=0;i<A*B;i++) o[i]-=v[i];
        }
    }
}
extern "C" int store(const U* x,I* y,int n){
    U M=std::numeric_limits<I>::max();
    for(int i=0;i<n;i++){
        if(x[i]>M && -x[i]>M) return 1;
        y[i]=x[i]<=M?(I)x[i]:-(I)(-x[i]);
    }
    return 0;
}
template<class L,class H> struct Word{
    L lo; H hi;
    static Word integer(I v){return {L(v),H(-(v<0))};}
    friend Word operator+(Word a,Word b){
        L v=a.lo+b.lo; return {v,H(a.hi+b.hi+(v<a.lo))};
    }
    friend Word operator-(Word a,Word b){
        return {L(a.lo-b.lo),H(a.hi-b.hi-(a.lo<b.lo))};
    }
    bool zero() const{return !lo && !hi;}
    bool neg() const{return (hi>>(sizeof(H)*8-1))!=0;}
    bool operator==(Word b) const{return lo==b.lo && hi==b.hi;}
};
template<class Z> int scan(const I* c,int nt,int D,int B,I* count,int* detail){
    constexpr int n=16;
    int maxraw=(D+n)*B+D;
    std::vector<Z> g(maxraw+1),fixed((B+1)*D*n),mix((B+1)*n*n);
    auto note=[&](int kind,int l,int h,int s,int p,int j){
        if(!detail[4]){
            detail[4]=kind;detail[5]=l;detail[6]=h;detail[7]=s;detail[8]=p;detail[9]=j;
        }
    };
    for(int l=0;l<nt;l++,c+=(B+1)*(D+1)){
        struct Entry{int a,b;Z value;};
        std::vector<Entry> terms;
        for(int b=0;b<=B;b++) for(int a=0;a<=D;a++)
            if(I v=c[b*(D+1)+a]) terms.push_back({a,B-b,Z::integer(v)});
        for(int m=1;m<=D+n;m++){
            int raw=B*m+D,top=raw-n;
            std::fill_n(g.begin(),raw+1,Z{});
            for(const auto& e:terms){
                int d=e.a+e.b*m;g[d]=g[d]+e.value;
            }
            for(int j=0;j<n;j+=2){
                Z x{},y{};
                for(int d=0;d<=raw;d++){x=x+g[d];y=y+x;g[d]=y;}
            }
            auto fail=[&](int code,int d){
                detail[0]=l;detail[1]=m;detail[2]=d;return code;
            };
            for(int d=top+1;d<=raw;d++) if(!g[d].zero()) return fail(1,d);
            for(int d=0;d<=top/2;d++) if(!(g[d]==g[top-d])) return fail(2,d);
            for(int d=0;d<=top;d++){
                if(g[d].neg()) return fail(3,d);
                if(m<=D) ++count[g[d].zero()?1:0];
            }
            if(m>D){
                int t=m-D-1;
                auto get=[&](int d){return d<=top?g[d]:Z{};};
                for(int h=0;h<=B;h++){
                    for(int s=0;s<D;s++) fixed[(h*D+s)*n+t]=get(h*m+s);
                    for(int i=0;i<=t;i++) mix[(h*n+i)*n+t-i]=get(h*m+D+i);
                }
            }
        }
        for(int h=0;h<=B;h++){
            for(int s=0;s<D;s++){
                Z* f=&fixed[(h*D+s)*n];
                for(int p=0;p<n;p++){
                    ++count[f[0].neg()?4:f[0].zero()?3:2];
                    if(f[0].neg()) note(1,l,h,s,p,0);
                    for(int x=0;x<n-p-1;x++) f[x]=f[x+1]-f[x];
                }
            }
            Z* t=&mix[h*n*n];
            for(int p=0;p<n;p++){
                Z row[n];std::copy_n(t,n-p,row);
                for(int j=0;j<n-p;j++){
                    ++count[row[0].neg()?7:row[0].zero()?6:5];
                    if(row[0].neg()) note(2,l,h,D,p,j);
                    for(int x=0;x<n-p-j-1;x++) row[x]=row[x+1]-row[x];
                }
                for(int i=0;i<n-p-1;i++) for(int j=0;j<n-p-i-1;j++)
                    t[i*n+j]=t[(i+1)*n+j]-t[i*n+j];
            }
        }
    }
    return 0;
}
extern "C" int cert(const I* c,int nt,int D,int B,int bits,I* count,int* detail){
    if(bits<=128) return scan<Word<V,V>>(c,nt,D,B,count,detail);
    if(bits<=192) return scan<Word<U,V>>(c,nt,D,B,count,detail);
    if(bits<=256) return scan<Word<U,U>>(c,nt,D,B,count,detail);
    return 4;
}
'''

def ip(x):
    return np.asarray(x, dtype=np.int32, order="C")

def reconstruct(u):
    if not u:
        return np.ones((1,1,1), dtype=np.int64)
    r,v,zz = choose(u)
    D,K = db(u)
    A,B = D+1,K+1
    ts = targets(u)
    lookup = {l:i for i,l in enumerate(ts)}
    out = np.zeros((len(ts),B,A,2),np.uint64)
    assert not any(pieri(v,u).values())
    for ix,y in enumerate((v,)+zz):
        f = J[y]
        fac = cfac(u).copy()
        fac.subtract(cfac(y))
        if ix:
            fac.update(pieri(v,y))
        triples = ip([(a,b,k) for (a,b),k in fac.items() if k])
        ids = []
        of = [0]
        for l in targets(y):
            if ix:
                ids.append(lookup[l])
            else:
                ids.extend(lookup[z] for z in strips(l,r))
            of.append(len(ids))
        of,ids = ip(of),ip(ids)
        lib.term(out.ctypes.data,f.ctypes.data,len(f),f.shape[2],f.shape[1],A,B,
                 of.ctypes.data,ids.ctypes.data,len(triples),triples.ctypes.data,1 if not ix else -1)
        refs[y] -= 1
        if refs[y] == 0:
            del J[y]
    c = np.empty(out.shape[:-1],dtype=np.int64)
    assert not lib.store(out.ctypes.data,c.ctypes.data,c.size), ("storage",u)
    assert np.array_equal(c,(-1)**sum(u)*c[:,::-1,::-1]), ("reciprocity",u)
    diag = np.zeros((B,A),np.int64)
    diag[0,0] = 1
    for (a,b),e in cfac(u).items():
        for _ in range(e):
            diag[b:,a:] -= diag[:B-b,:A-a].copy()
    assert np.array_equal(c[lookup[u]],diag), ("diagonal",u)
    return c

def exact(f,B,m,d):
    return sum(int(f[b,a])*comb(d-a-(B-b)*m+15,15)
               for b,a in zip(*np.nonzero(f)) if a+(B-b)*m<=d)

with TemporaryDirectory(prefix="wilson16-") as tmp:
    w = Path(tmp)
    (w/"engine.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(w/"engine.cpp"),
                    "-o",str(w/"engine.so")], check=True)
    lib = ct.CDLL(str(w/"engine.so"))
    P,K = ct.c_void_p,ct.c_int
    lib.term.argtypes = [P,P,K,K,K,K,K,P,P,K,P,K]
    lib.term.restype = None
    lib.store.argtypes = [P,P,K]
    lib.store.restype = K
    lib.cert.argtypes = [P,K,K,K,K,P,P]
    lib.cert.restype = K
    J = {}
    total = [0]*8
    done = pairs = params = maxbits = 0
    bad_difference = None
    for n in range(17):
        for u in reversed(parts(n)):
            if u not in needed:
                continue
            c = reconstruct(u)
            if refs[u]:
                J[u] = c
            if u not in wanted:
                continue
            ts = targets(u)
            D,B = db(u)
            M = B*(D+16)+D
            # Also bounds the 16 prefix-sum passes and all order <=15 differences.
            bound = (D+1)*(B+1)*max(-int(c.min()),int(c.max()))*comb(M+15,15)*2**15
            bits = bound.bit_length()+1
            count = np.zeros(8,np.int64)
            detail = np.zeros(10,np.int32)
            rc = lib.cert(c.ctypes.data,len(ts),D,B,bits,count.ctypes.data,detail.ctypes.data)
            if rc:
                assert rc<=3, ("word width",u,bits)
                l,m,d = map(int,detail[:3])
                print("STOP",("remainder","reciprocity","negative scalar")[rc-1],
                      "mu,lambda,m,d,coefficient",u,ts[l],m,d,exact(c[l],B,m,d),flush=True)
                raise SystemExit
            v = count.tolist()
            assert sum(v[:2]) == len(ts)*sum(B*m+D-15 for m in range(1,D+1))
            assert sum(v[2:5]) == len(ts)*(B+1)*D*16
            assert sum(v[5:]) == len(ts)*(B+1)*136
            if detail[4] and bad_difference is None:
                kind,l,h,s,p,j = map(int,detail[4:])
                bad_difference = (u,ts[l],kind,h,s,p,j)
            if u == (6,4,3,2,1):
                for l,f in zip(ts,c):
                    coeffs = [exact(f,B,1,d) for d in range(B+D-15)]
                    support = [d for d,x in enumerate(coeffs) if x]
                    if support:
                        print("checkpoint mu,lambda,m,D,B,first degree,nonzero coefficients:",
                              u,l,1,D,B,support[0],[(d,coeffs[d]) for d in support],flush=True)
                        break
            total = [a+b for a,b in zip(total,v)]
            done += 1
            pairs += len(ts)
            params += D
            maxbits = max(maxbits,bits)
            if done%25 == 0:
                print("progress",FIRST+done,"elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>267:
                break
        if time.monotonic()-start>267:
            break
    print("source interval [start,end), pairs, finite parameters, maximum signed bits:",
          (FIRST,FIRST+done),pairs,params,maxbits)
    print("finite (+,0), fixed (+,0,-), mixed (+,0,-):",total)
    print("first negative Newton difference (not a witness):",bad_difference)
    print("complete" if done==len(wanted) else "partial")
```

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes, shutil, subprocess, time
import numpy as np

# Self-contained: no files from earlier runs are needed.
cpp = r'''
#include <algorithm>
#include <cstdint>
using namespace std;
using U = uint64_t;
struct LR {
    int b[12]{}, a[8]{}, t[12]{}, x[9][8]{}, used[8]{};
    int k=0, stop=0, count=0;
    void row(int i) {
        if (count>=stop) return;
        if (i==8) { ++count; return; }
        fill(i,0,t[i]-b[i],i?b[i-1]-b[i]:1000,0);
    }
    void fill(int i,int j,int rem,int col,int prefix) {
        if (j==k) {
            if (rem) return;
            for(int q=0;q<k;q++) used[q]+=x[i][q];
            row(i+1);
            for(int q=0;q<k;q++) used[q]-=x[i][q];
            return;
        }
        int hi=min({rem,col,a[j]-used[j]});
        if(j) hi=min(hi,used[j-1]-used[j]);
        int lo=max(0,t[i+k-1-j]-b[i]-prefix);
        if(j==k-1) lo=max(lo,rem);
        for(int v=lo;v<=hi && count<stop;v++) {
            x[i][j]=v;
            fill(i,j+1,rem-v,col-v+(i?x[i-1][j]:0),prefix+v);
        }
    }
    int calc(U B,U A,U T,int cap) {
        int mass=0;
        for(int i=0;i<8;i++) {
            b[i]=B&63; B>>=6; a[i]=A&63; A>>=6; t[i]=T&63; T>>=6;
            if(a[i]) k=i+1;
            if(b[i]>t[i]) return 0;
            mass+=t[i]-b[i]-a[i];
        }
        if(mass) return 0;
        if(!k) return 1;
        for(int i=0;i+k<8;i++) if(t[i+k]>b[i]) return 0;
        stop=cap; row(0); return count;
    }
};
extern "C" int coeff(U b,U a,U t,int cap) {
    LR v; return v.calc(b,a,t,cap);
}
struct Double {
    U a,b,t; int r,h[9]{},ans=0;
    void rec(int i,int left,int upper,U x) {
        if(ans>=7) return;
        if(i==8) {
            if(left) return;
            int p=r==6?coeff(x,2+(U(2)<<6),t,7):1;
            if(p) ans+=p*coeff(b,a,x,7);
            return;
        }
        int lo=max(0,h[i]-upper);
        if(i>=r) lo=max(lo,h[i]);
        int hi=min({left,h[i],r==6?2:h[i]-h[i+1]});
        for(int z=lo;z<=hi;z++)
            rec(i+1,left-z,h[i]-z,x+(U(h[i]-z)<<(6*i)));
    }
};
extern "C" int doubled(U b,U a,U t,int r) {
    Double d; d.b=2*b; d.a=2*a; d.t=2*t; d.r=r;
    for(int i=0;i<8;i++) d.h[i]=(d.t>>(6*i))&63;
    d.rec(0,4,1000,0); return min(d.ans,7);
}
'''
tmp = TemporaryDirectory(prefix="lr_pieri_")
libpath = str(Path(tmp.name)/"lr.so")
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",libpath],
               input=cpp,text=True,check=True)
lib = ctypes.CDLL(libpath)
for f in (lib.coeff,lib.doubled):
    f.argtypes=[ctypes.c_uint64]*3+[ctypes.c_int]
    f.restype=ctypes.c_int
def enc(p): return sum(v<<(6*i) for i,v in enumerate(p))
unit=tuple(1<<(6*i) for i in range(8))
def cf(b,a,t): return lib.coeff(enc(b),enc(a),enc(t),10**8)
assert cf((2,1),(2,1),(3,2,1))==2
assert cf((2,2,1,1),(2,2,1,1),(3,3,2,2,1,1))==3
assert cf((3,2,1),(2,2),(4,3,2,1))==2

def sums(p):
    s=[0]
    for v in p: s += [z+v for z in s]
    return s
H={1:[]}
for m in range(2,9):
    h=[]
    for k in range(1,m):
        sets=[]
        for I in combinations(range(m),k):
            p=tuple(I[j]-j for j in reversed(range(k)))
            sets.append((sum(1<<i for i in I),sum(p),sums(p)))
        by={}
        for K,d,z in sets: by.setdefault(d,[]).append((K,z))
        for I,a,x in sets:
            for J,b,y in sets:
                for K,z in by.get(a+b,()):
                    if all(z[w]<=x[u]+y[v] for u,v,w in H[k]):
                        h.append((I,J,K))
    H[m]=h
assert len(H[8])==8752
def matrix(P):
    V=np.asarray(P,dtype=np.int16).T
    X=np.zeros((1<<len(V),V.shape[1]),np.int16)
    for i,v in enumerate(V):
        k=1<<i
        X[k:2*k]=X[:k]+v
    return X
def bounds(m,a,b,n,outer):
    groups={}
    for i,j,k in H[m]:
        key,uv=(j,(k,i)) if outer else (k,(i,j))
        groups.setdefault(key,[]).append(uv)
    tests=[]
    levels=np.arange(n+3)[:,None]
    for key in sorted(groups,key=lambda k:min(k.bit_count(),m-k.bit_count())):
        u,v=np.asarray(groups[key]).T
        ok=(levels>(a[u]-b[v]).max(axis=0) if outer
            else levels<=(a[u]+b[v]).min(axis=0))
        tests.append((key,[int.from_bytes(w.tobytes(),"little")
                           for w in np.packbits(ok,axis=1,bitorder="little")]))
    return tests
def parts(n,k,w):
    if k==1:
        if 0<=n<=w: yield (n,)
    else:
        for i in range(min(w,n),(n+k-1)//k-1,-1):
            for p in parts(n-i,k-1,i): yield (i,)+p
def shapes(k): return [v[::-1] for v in combinations_with_replacement(range(1,9),k)]
def pad(p,k): return p+(0,)*(k-len(p))
def pack(a,C,b):
    l=(b[0]+C[0],)*3+(b[0],)*len(C)+(0,)*len(b)
    return l,tuple(v+w for v,w in zip(l,a+C+b))
def bits(seq):
    return int.from_bytes(np.packbits(seq,bitorder="little").tobytes(),"little")
def remove(t,z):
    x=list(t)
    for i in z: x[i]-=1
    return tuple(x)
def removal_table(t,r):
    co=[i for i in range(8) if t[i]>(t[i+1] if i<7 else 0)]
    Z=list(combinations(co,2))
    if r==6: Z += [(i-1,i) for i in co if i and t[i-1]==t[i]]
    else: Z += [(i,i) for i in co if t[i]-(t[i+1] if i<7 else 0)>=2]
    return co,Z
def detail(a,C,b,t,M):
    mt=tuple(M*v for v in t)
    ma=tuple(M*v for v in a)
    mb=tuple(M*v for v in b)
    mc=tuple(M*v for v in C)
    out=[]
    for z in combinations_with_replacement(range(8),2*M):
        x=remove(mt,z)
        if x[-1]<0 or any(i<j for i,j in zip(x,x[1:])): continue
        p=cf(x,mc,mt)
        if p:
            q=cf(mb,ma,x)
            if M==1 or q: out.append((z,q,p))
    return out

first={}
def grade(r,n):
    C=(1,1) if r==6 else (2,)
    D={}
    for b in shapes(r-3): D.setdefault(sum(b),[]).append(b)
    pairs=[(a,b) for a in shapes(3) for b in D.get(n-sum(a),())
           if b[0]+C[0]>=3 and a[0]+b[0]+C[0]-b[-1]>=3]
    R=Counter()
    if not pairs: return R
    A,B=zip(*pairs)
    E=list(zip(map(enc,A),map(enc,B)))
    L,V=zip(*(pack(a,C,b) for a,b in pairs))
    inner=bounds(r,matrix([pad(a,r) for a in A]),matrix([pad(b,r) for b in B]),n,False)
    outer=bounds(8,matrix(V),matrix(L),n,True)
    allbits=(1<<len(pairs))-1
    large=bits([max(v[0]-v[7],l[0]-l[7])>=6 for v,l in zip(V,L)])
    core4=bits([min(v[0]-v[7],l[0]-l[7])>=4 for v,l in zip(V,L)])
    core7=bits([max(v[0]-v[7],l[0]-l[7])>=7 for v,l in zip(V,L)])
    @lru_cache(None)
    def support(x):
        if any(x[r:]): return 0
        s=sums(x[:r]); p=allbits
        for k,tab in inner:
            p &= tab[s[k]]
            if not p: break
        return p
    @lru_cache(120000)
    def single(a,b,t): return lib.coeff(b,a,t,2)==1
    tails=((0,0),(1,0),(1,1)) if r==6 else ((0,),(1,),(2,))
    for tail in tails:
        for lead in parts(n+2-sum(tail),r,16+C[0]):
            if lead[-1]<tail[0]: continue
            t=lead+tail
            spread=t[0]-t[7]
            if spread<3: continue
            s=sums(t); ok=allbits if spread>=6 else large
            for k,tab in outer:
                ok &= tab[s[k]]
                if not ok: break
            if not ok: continue
            co,Z=removal_table(t,r)
            R["eligible"]+=ok.bit_count()
            core=(ok & core4 & (allbits if spread>=7 else core7)) if spread>=4 else 0
            old=not any(tail) and len(co)>=4
            if old: R["turn1 eligible"]+=core.bit_count()
            P={}
            one=two=three=four=0
            for z in Z:
                p=ok&support(remove(t,z))
                if p:
                    P[z]=p
                    four |= three&p
                    three |= two&p
                    two |= one&p
                    one |= p
            exact=three&~four
            if not exact: continue
            R["three positive"]+=exact.bit_count()
            if old: R["turn1 three positive"]+=(core&exact).bit_count()
            et=enc(t)
            good=exact
            for (i,j),p in P.items():
                x=good&p; ex=et-unit[i]-unit[j]
                while x:
                    bit=x&-x; x-=bit
                    ea,eb=E[bit.bit_length()-1]
                    if not single(ea,eb,ex): good ^= bit
            if not good: continue
            R["three unit"]+=good.bit_count()
            R["three unit, four or more corners"]+=good.bit_count()*(len(co)>=4)
            if r==6:
                hit=0
                for z,w in combinations(P,2):
                    if len({t[i] for i in z+w})==4: hit |= P[z]&P[w]
                R["disjoint shortcut"]+=(hit&good).bit_count()
            elif len(co)>=4:
                for i,j,k in combinations(co,3):
                    tri=good&P.get((i,j),0)&P.get((i,k),0)&P.get((j,k),0)
                    R["triangle pattern"]+=tri.bit_count()
                    if not tri: continue
                    for v in co:
                        if v in (i,j,k): continue
                        x=remove(tuple(2*h for h in t),(i,j,k,v))
                        if any(x[r:]): continue
                        sx=sums(x[:r]); hit=tri
                        for K,tab in inner:
                            hit &= tab[(sx[K]+1)//2]
                            if not hit: break
                        R["positive extra corner"]+=hit.bit_count()
            while good:
                bit=good&-good; good-=bit; idx=bit.bit_length()-1
                ea,eb=E[idx]
                d=lib.doubled(eb,ea,et,r)
                R["H2="+str(d) if d<7 else "H2>=7"]+=1
                key=(r,d)
                if (core&bit) and key not in first:
                    a,b=pairs[idx]
                    e1=detail(a,C,b,t,1); e2=detail(a,C,b,t,2)
                    assert sum(p*q for z,p,q in e1)==3
                    assert min(7,sum(p*q for z,p,q in e2))==d
                    first[key]=(a,C,b,L[idx],t,V[idx],e1,e2)
                    print("EXAMPLE A,C,B,lambda,mu,nu, channel tables (zero-based removed rows, inner LR, outer LR)",
                          key,first[key],flush=True)
    support.cache_clear(); single.cache_clear()
    return R

start=time.monotonic()
totals={6:Counter(),7:Counter()}
for n in range(6,57):
    for r in (6,7):
        if n<=8*r: totals[r].update(grade(r,n))
    if n%5==0 or n==56 or time.monotonic()-start>235:
        print("through",n,"seconds",round(time.monotonic()-start,1),
              "domino",dict(totals[6]),"row",dict(totals[7]),flush=True)
    if time.monotonic()-start>235: break
if n==56:
    assert totals[6]["turn1 eligible"]==2528556
    assert totals[7]["turn1 eligible"]==19698866
    assert totals[6]["turn1 three positive"]==0 and totals[7]["turn1 three positive"]==7156
tmp.cleanup()
```

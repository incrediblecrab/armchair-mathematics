```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes, shutil, subprocess, time
import numpy as np

# Bound the degree for the same three-unit-channel cases, not just H(2).
# Equal boundary slopes force equal parallel slopes on the next inward
# layer by hive rhombus interlacing. Record all forced vertex differences.
def gapmask(p):
    return sum(1 << i for i in range(7) if p[i] != p[i+1])

@lru_cache(None)
def free_components(ml, mm, mn):
    n = 8
    points = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    parent = {p:p for p in points}
    def root(p):
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p
    def link(p,q):
        parent[root(p)] = root(q)
    for i,j in points:
        if i*j == 0 or i+j == n:
            link((i,j),(0,0))
    for mask,pt in [(ml,lambda i,s:(i,s)),
                    (mm,lambda i,s:(n-i-s,i)),
                    (mn,lambda i,s:(s,i))]:
        start=0
        for end in range(1,n+1):
            if end<n and not mask & (1<<(end-1)):
                continue
            for s in range(1,end-start):
                for i in range(start,end-s):
                    link(pt(i,s),pt(i+1,s))
            start=end
    return len({root(p) for p in points})-1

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
@lru_cache(None)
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

# Independent base count via cell-by-cell LR reading words, capped at two.
cpp=r'''
#include <cstdint>
using U=uint64_t;
struct Count {
    int b[8]{},a[3]{},t[8]{},used[3]{},cell[8][20]{},out=0;
    void rec(int i,int j) {
        while(i<8 && j<=b[i]) { ++i; if(i<8) j=t[i]; }
        if(i==8) { ++out;return; }
        int lo=(i && j>b[i-1])?cell[i-1][j]+1:0;
        int hi=j<t[i]?cell[i][j+1]:2;
        for(int k=lo;k<=hi && out<2;++k) {
            if(used[k]==a[k] || (k && used[k-1]<=used[k])) continue;
            cell[i][j]=k;
            ++used[k];rec(i,j-1);--used[k];
        }
    }
};
extern "C" int lr(U b,U a,U t) {
    Count q;
    for(int i=0;i<8;i++) {
        q.b[i]=b&31; b>>=5; q.t[i]=t&31; t>>=5;
        if(q.t[i]<q.b[i]) return 0;
        if(i<3) {q.a[i]=a&31;a>>=5;}
    }
    q.rec(0,q.t[0]);return q.out;
}
'''
tmp=TemporaryDirectory(prefix="pieri_degree_")
so=str(Path(tmp.name)/"count.so")
subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                "-x","c++","-","-o",so],input=cpp,text=True,check=True)
lib=ctypes.CDLL(so)
lib.lr.argtypes=[ctypes.c_uint64]*3
lib.lr.restype=ctypes.c_int
def enc(p): return sum(v<<(5*i) for i,v in enumerate(p))
unit=[1<<(5*i) for i in range(8)]
assert lib.lr(enc((2,1)),enc((2,1)),enc((3,2,1)))==2
profiles={6:Counter(),7:Counter()}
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
    ML=list(map(gapmask,L)); MV=list(map(gapmask,V))
    inner=bounds(r,matrix([pad(a,r) for a in A]),matrix([pad(b,r) for b in B]),n,False)
    outer=bounds(8,matrix(V),matrix(L),n,True)
    allbits=(1<<len(pairs))-1
    large=bits([max(v[0]-v[7],l[0]-l[7])>=6 for v,l in zip(V,L)])
    @lru_cache(None)
    def support(x):
        if any(x[r:]): return 0
        s=sums(x[:r]); p=allbits
        for k,tab in inner:
            p &= tab[s[k]]
            if not p: break
        return p
    @lru_cache(120000)
    def single(a,b,t): return lib.lr(b,a,t)==1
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
            co=[i for i in range(8) if t[i]>(t[i+1] if i<7 else 0)]
            Z=list(combinations(co,2))
            if r==6: Z += [(i-1,i) for i in co if i and t[i-1]==t[i]]
            else: Z += [(i,i) for i in co if t[i]-(t[i+1] if i<7 else 0)>=2]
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
            good=three&~four
            if not good: continue
            et=enc(t)
            for (i,j),p in P.items():
                x=good&p; ex=et-unit[i]-unit[j]
                while x:
                    bit=x&-x; x-=bit
                    ea,eb=E[bit.bit_length()-1]
                    if not single(ea,eb,ex): good ^= bit
            mm=gapmask(t)
            while good:
                bit=good&-good;good-=bit; idx=bit.bit_length()-1
                profile=(ML[idx],mm,MV[idx])
                d=free_components(*profile)
                profiles[r][profile]+=1
                R[d]+=1
    support.cache_clear(); single.cache_clear()
    return R
start=time.monotonic()
totals={6:Counter(),7:Counter()}
for n in range(6,57):
    for r in (6,7):
        if n<=8*r: totals[r].update(grade(r,n))
    if n%10==0 or n==56 or time.monotonic()-start>235:
        print("through",n,"degree upper-bound histogram",totals,
              "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
print("distinct gap-mask triples", {r:len(c) for r,c in profiles.items()})
print("row profiles (lambda,mu,nu gap masks; count)", sorted(profiles[7].items()))
if n==56:
    assert sum(totals[6].values())==0 and sum(totals[7].values())==14742
tmp.cleanup()
```

```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from time import monotonic
import base64, zlib, hashlib, subprocess, random
import numpy as np

start = monotonic()
def shape(v):
    a = v[0]
    w = tuple(i-a for i in v)
    g = gcd(*w)
    w = tuple(i//g for i in w)
    return min(w,tuple(w[-1]-i for i in w[::-1]))
def bm(v): return sum(1<<i for i in v)
def inds(m): return tuple(i for i in range(57) if m>>i&1)
def places(s):
    for w in {s,tuple(s[-1]-i for i in s[::-1])}:
        for h in range(1,56//s[-1]+1):
            for j in range(57-h*s[-1]):
                yield bm(j+h*i for i in w)

raw=zlib.decompress(base64.b85decode("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G"))
quart={m for i in range(0,len(raw),3) for m in places((0,*raw[i:i+3]))}
assert len(quart)==9048
older=[(0,3,4,10,13),(0,1,3,8,46,51,53,54),(0,1,4,5,6,14),
       (0,6,13,15,16,18),(0,1,12,22,51,53)]
new=[(0,13,15,18,31,51),(0,1,5,7,8,19),(0,9,12,13,22,38),
     (0,5,21,30,34,41),(0,7,11,20,25,41),(0,5,13,20,33,54),
     (0,5,24,33,38,54),(0,2,26,33,35,51),(0,4,14,34,39,52),
     (0,13,27,31,38,53),(0,2,9,19,23,26),(0,7,21,34,41,51),
     (0,1,12,13,22,40)]
other={m for s in older+new for m in places(shape(s))}
bench=[sum(isqrt(1+24*i)**2==1+24*i for i in range(n)) for n in range(58)]
# Only the established bounds for 6..52 enter the enumeration. No
# length-52 rigidity, reported 53/54 bound, or overlap threshold enters.
span=[0]+[max([k-1]+[n for n in range(6,53) if bench[n]<k]) for k in range(1,14)]
bounds={}
for h in range(2,12):
    for r in range(h):
        line=tuple(range(r,57,h))
        for cap in sorted(set(bench[6:53])):
            n=min(len(line),max(i for i in range(6,53) if bench[i]==cap))
            if n>cap:
                for j in range(len(line)-n+1):
                    m=bm(line[j:j+n])
                    bounds[m]=min(bounds.get(m,57),cap)

cpp=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
using U=uint64_t;
U tri[57][57][57];
int spanmin[14],sel[14],D;
vector<U> extra,ending[57];
vector<pair<U,int>> caps;
FILE *out;
unsigned long long nodes,leaves,passed;
int pop(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
void go(int k,U mask,U avail){
    ++nodes;
    // The chosen increasing indices are sel[1],...,sel[k], and sel[0]=D.
    // The next one has sorted zero-based position k in the 13-mask.
    int need=12-k;
    int lo=sel[k]+1,hi=D-spanmin[13-k];
    for(int i=0;i<k;i++)lo=max(lo,sel[1+i]+spanmin[k-i+1]);
    if(lo>hi)return;
    avail&=(~U(0)<<lo);
    U opts=avail&((U(1)<<(hi+1))-1);
    while(opts){
        if(pop(avail)<need)return;
        U b=opts&-opts;opts^=b;avail^=b;
        int x=bit(b);U next=mask|b;
        bool ok=true;
        for(U w:ending[x])if((next&w)==w){ok=false;break;}
        if(!ok)continue;
        if(need==1){
            ++leaves;
            for(auto c:caps)if(pop(next&c.first)>c.second){ok=false;break;}
            if(ok){
                ++passed;
                if(fwrite(&next,sizeof(next),1,out)!=1)abort();
            }
        }else{
            U ban=0;
            for(int i=0;i<=k;i++){
                const U *row=tri[x][sel[i]];
                for(int j=0;j<i;j++)ban|=row[sel[j]];
            }
            if(pop(avail&~ban)<need-1)continue;
            sel[k+1]=x;
            go(k+1,next,avail&~ban);
        }
    }
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    out=fopen(argv[1],"wb");if(!out)return 3;
    int nq,ne,nc;cin>>nq>>ne>>nc;
    for(int i=0;i<14;i++)cin>>spanmin[i];
    for(int j=0;j<nq;j++){
        U w;cin>>w;array<int,4>a{};
        for(int i=0;i<4;i++){a[i]=bit(w);w&=w-1;}
        do{tri[a[0]][a[1]][a[2]]|=U(1)<<a[3];}
        while(next_permutation(a.begin(),a.end()));
    }
    for(int j=0;j<ne;j++){U w;cin>>w;extra.push_back(w);}
    for(int j=0;j<nc;j++){U w;int c;cin>>w>>c;caps.emplace_back(w,c);}
    if(!cin)return 4;
    for(D=spanmin[13];D<=56;D++){
        for(auto &v:ending)v.clear();
        U ends=(U(1)<<D)|1, inside=(U(1)<<(D+1))-1;
        for(U w:extra)if((w&inside)==w){
            U v=w&~ends;if(!v)abort();
            ending[63-__builtin_clzll(v)].push_back(v);
        }
        sel[0]=D;sel[1]=0;nodes=leaves=passed=0;
        go(1,ends,inside&~ends);
        cout<<"span "<<D<<" nodes "<<nodes<<" leaves "<<leaves<<" survivors "<<passed<<endl;
    }
    return fclose(out)!=0;
}
"""
compiler=which("g++") or which("clang++")
assert compiler, "The exact bitset enumerator requires a C++17 compiler."
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"enum.cpp").write_text(cpp)
    subprocess.run([compiler,"-O3","-march=native","-std=c++17",str(p/"enum.cpp"),"-o",str(p/"enum")],
                   check=True)
    data="\n".join([f"{len(quart)} {len(other)} {len(bounds)}"," ".join(map(str,span)),
                    *map(str,sorted(quart)),*map(str,sorted(other)),
                    *(f"{m} {c}" for m,c in bounds.items())])
    subprocess.run([str(p/"enum"),str(p/"out.bin")],input=data,text=True,check=True,timeout=185)
    pool=np.fromfile(p/"out.bin",dtype=np.uint64)
pool.sort()
assert not len(pool) or np.all(pool[1:]>pool[:-1])
print("All unrestricted shifted survivors",len(pool),"digest sorted little-endian uint64",
      hashlib.sha256(pool.astype('<u8',copy=False).tobytes()).hexdigest(),
      "elapsed",round(monotonic()-start,1),flush=True)

M=bm(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
hist=Counter()
reported=Counter()
target=shape(inds(M))
for e in pool:
    m=int(e);D=m.bit_length()-1
    hist[D,(m&M).bit_count()]+=1
    if D<54:continue
    fail=False
    for j in range(6):
        w=m&(((1<<52)-1)<<j)
        if w.bit_count()==12 and shape(inds(w))!=target:
            fail=True;break
    if not fail:
        reported[D,(m&M).bit_count()]+=1
print("Histogram (actual span, benchmark overlap) after established caps",sorted(hist.items()),flush=True)
print("Same after separately reported Q(54) cap and rigidity",sorted(reported.items()),flush=True)
assert not any(k>=10 and D>=54 for D,k in hist)

# Small residual populations can be sent in full. For larger ones, determine
# which short sextuple shapes offer the greatest reuse for a certificate.
if len(pool) and len(pool)<=200:
    print("All residual masks:",[inds(int(m)) for m in pool],flush=True)
elif len(pool):
    rng=random.Random(571313)
    sample=rng.sample(range(len(pool)),min(3500,len(pool)))
    @lru_cache(maxsize=180000)
    def canon(w):return shape(w)
    freq=Counter()
    for j in sample:
        v=inds(int(pool[j]))
        ss=set()
        for t in combinations(v,6):
            w=tuple(x-t[0] for x in t)
            if w[-1]<=28:ss.add(canon(w))
        freq.update(ss)
    good={}
    for p in (7,11,13,17,19,23,29,31,37,41):
        qr={i*i%p for i in range(1,p)}
        good[p]=[bm(r for r in range(p) if (x-r)%p in qr or x==r) for x in range(p)]
        good[p]+=[bm(r for r in range(p) if (x-r)%p not in qr) for x in range(p)]
    def usable(s):
        for p,masks in good.items():
            w=bm(set(i%p for i in s))
            if w.bit_count()==6 and not any(w&~a==0 for a in masks):return p
        return 0
    picks=[(s,n,usable(s)) for s,n in freq.most_common() if usable(s)][:32]
    print("Most reusable sample sextuples (shape, mask count, first infinity-only prime), sample size",
          len(sample),picks,flush=True)
    print("Example exact surviving masks by span:",
          [(D,inds(int(next(x for x in pool if int(x).bit_length()==D+1))))
           for D in sorted({d for d,k in hist})],flush=True)
```

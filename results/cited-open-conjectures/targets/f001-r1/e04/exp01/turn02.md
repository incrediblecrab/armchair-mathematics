```python
from pathlib import Path
import pickle, subprocess, time
from fractions import Fraction
import numpy as np

# Compute K_{mu,(d,...,d)} once per shape, independently of t-degree.
# Removing the last letter is a multiplicity-one interlacing step.
Path("central.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <unordered_map>
using U = uint64_t;
using W = __uint128_t;
int d;
std::unordered_map<U,W> cache[12];

W kostka(U, int);
W children(const int* a, int r, int i, int left, U partial) {
    if (i == r-1) return kostka(partial, r-1);
    // Child part i is a[i]-v. Total v is d-a[r-1].
    // The remaining capacities telescope to a[i+1]-a[r-1].
    int lo = std::max(0, left-(a[i+1]-a[r-1]));
    int hi = std::min(left, a[i]-a[i+1]);
    W s = 0;
    for (int v=lo; v<=hi; ++v) {
        W x = children(a,r,i+1,left-v,(partial<<5)|(a[i]-v));
        if (__builtin_add_overflow(s,x,&s)) throw std::overflow_error("K");
    }
    return s;
}
W kostka(U mu, int r) {
    if (r==1) return mu==U(d);
    auto& m=cache[r];
    auto it=m.find(mu);
    if (it!=m.end()) return it->second;
    std::array<int,12> a{};
    U t=mu;
    for(int i=r-1;i>=0;--i,t>>=5) a[i]=t&31;
    W x=(a[r-1]<=d && d<=a[0]) ? children(a.data(),r,0,d-a[r-1],0) : 0;
    m.emplace(mu,x);
    return x;
}
int main(int argc,char** argv) {
    int n=std::atoi(argv[1]); d=n-1;
    U mu;
    while(std::fread(&mu,sizeof(mu),1,stdin)==1) {
        W c=kostka(mu,n);
        U limbs[2]={U(c),U(c>>64)};
        if (std::fwrite(limbs,sizeof(U),2,stdout)!=2) return 2;
    }
    return std::ferror(stdin) || std::ferror(stdout);
}
''')
subprocess.run(["g++","-O3","-std=c++17","central.cpp","-o","central"],check=True)
MASK=(1<<64)-1
for n in (9,10):
    start=time.monotonic()
    N=n*(n-1)//2
    with open(f"stair_schur_{n}.pkl","rb") as f:
        D=pickle.load(f)
    keys=np.fromiter(D,dtype=np.uint64,count=len(D))
    keys.tofile(f"keys{n}.bin")
    with open(f"keys{n}.bin","rb") as inp, open(f"central{n}.bin","wb") as out:
        subprocess.run(["./central",str(n)],stdin=inp,stdout=out,check=True)
    limbs=np.fromfile(f"central{n}.bin",dtype=np.uint64).reshape(-1,2)
    assert len(limbs)==len(D)
    P=[0]*(N+1)
    Q=[0]*(N+1)
    schur=np.empty((len(D),N+1),dtype=np.int64)
    for i,(p,(lo,hi)) in enumerate(zip(D.values(),limbs)):
        K=int(lo)+(int(hi)<<64)
        assert K>0
        row=[]
        for k in range(N+1):
            c=p & MASK
            if c>=1<<63:
                c-=1<<64
            p=(p-c)>>64
            row.append(c)
            if c>=0:
                P[k]+=c*K
            else:
                Q[k]-=c*K
        assert p==0
        schur[i]=row
    schur.tofile(f"coeff{n}.bin")
    best=max((Fraction(q,p),k) for k,(p,q) in enumerate(zip(P,Q)) if p)
    ratio,k=best
    print("rank",n,"central best degree",k,"P",P[k],"Q",Q[k],
          "reduced Q/P",ratio,"net",P[k]-Q[k],
          "negative degrees",[j for j in range(N+1) if P[j]<Q[j]],
          "elapsed",round(time.monotonic()-start,2),flush=True)
    if n==9:
        assert (P[k],Q[k],k)==(10545186615,194127126,23)
    del schur,D
```

```python
from functools import lru_cache
from pathlib import Path
import struct
import subprocess
import time

# Finish the four rank-11 degrees not exhausted in the previous run.
start = time.monotonic()
B = 1 << 64
mask = B - 1
degrees = (11, 12, 13, 14)

def pack(xs):
    p = 0
    for x in xs:
        p = (p << 5) | x
    return p

def step(D, r):
    # Prepending 2r and choosing j tail variables gives t^j e_j.
    # After vertical Pieri, straighten the new leading alternant exponent.
    ones = [pack([1]*i) for i in range(r+1)]
    lows = [(1 << (5*i))-1 for i in range(r+1)]
    opts = []
    for v in range(1 << r):
        j = v.bit_count()
        inc = sum(((v >> i) & 1) << (5*i) for i in range(r))
        opts.append((v & ~(v >> 1), j, 2*r-j, inc))

    @lru_cache(None)
    def legal(eq):
        return [(j,h,inc) for bad,j,h,inc in opts if not (bad & eq)]

    R = {}
    top = 5*(r-1)
    for mu, f in D.items():
        eq = sum(1 << i for i in range(r-1)
                 if ((mu >> (5*i)) & 31) == ((mu >> (5*i+5)) & 31))
        shifted = [f << (64*j) for j in range(r+1)]
        for j,h,inc in legal(eq):
            u, c = mu+inc, 0
            if (u >> top) <= h:
                key = (h << (5*r)) | u
            else:
                while c < r and ((u >> (top-5*c)) & 31) > h+c+1:
                    c += 1
                if c < r and ((u >> (top-5*c)) & 31) == h+c+1:
                    continue
                q = 5*(r-c)
                key = (((u >> q)-ones[c]) << (q+5)) | ((h+c) << q) | (u & lows[r-c])
            R[key] = R.get(key,0) + (-shifted[j] if c%2 else shifted[j])
    return {m:f for m,f in R.items() if f}

@lru_cache(None)
def dominant_count(n, i, remaining, upper):
    if i == n:
        return int(remaining == 0)
    # The first i+1 parts may not exceed the corresponding staircase prefix.
    prefix_cap = (i+1)*(2*(n-1)-i)
    used = n*(n-1)-remaining
    lo = (remaining+n-i-1)//(n-i)
    hi = min(upper, remaining, prefix_cap-used)
    return sum(dominant_count(n,i+1,remaining-v,v) for v in range(lo,hi+1))

D = {0:1}
for r in range(1,11):
    D = step(D,r)
    if r == 5:
        assert D[pack((6,6,6,4,4,4))] == B**8+2*B**9+3*B**10-B**11
    if r in (9,10):
        n = r+1
        print("rank",n,"dominant contents dominated by staircase",
              dominant_count(n,0,n*(n-1),2*(n-1)),
              "nonzero Schur polynomials",len(D),flush=True)
assert len(D) == 716542

# True signed coefficients have magnitude <= 2^55, so raw limb k
# needs exactly one correction if raw limb k-1 has its high bit set.
def digit(p,k):
    raw = (p >> (64*k)) & mask
    return raw - (B if raw >= B//2 else 0) + ((p >> (64*k-1)) & 1)

record = struct.Struct("=Q4q")
support = [0]*4
negative = [0]*4
with open("low.bin","wb") as fd:
    for mu,p in D.items():
        v = tuple(digit(p,k) for k in degrees)
        if any(v):
            fd.write(record.pack(mu,*v))
        for j,c in enumerate(v):
            support[j] += c != 0
            negative[j] += c < 0
del D
assert support == [516688,550753,571308,579449]
assert negative == [6,20,34,70]
print("rank 11 rebuilt root supports",support,"negative entries",negative,
      "elapsed",round(time.monotonic()-start,1),flush=True)

Path("finish.cpp").write_text(r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t; using U=uint64_t;
constexpr int n=11,M=20;
constexpr I empty_slot=numeric_limits<I>::min();
struct Row { U key; I v[4]; };
struct Entry { int index; I c; };
vector<Entry> root[4];
int C[32][12], smallest[12], degree;
vector<I> slots[12];
U nodes,prunes,negLeaves;
I add(I x,I y) {
    I s;
    if(__builtin_add_overflow(x,y,&s) || s==empty_slot) throw overflow_error("signed count");
    return s;
}
int indexOf(const int* a,int r) {
    int idx=0;
    for(int i=0;i<r;++i) idx+=C[a[i]+r-1-i][r-i];
    return idx;
}
void unrank(int idx,int r,int* a) {
    int z=M+r-1;
    for(int i=0;i<r;++i) {
        int h=r-i;
        while(C[z][h]>idx) --z;
        idx-=C[z][h]; a[i]=z-h+1; --z;
    }
}
template<int H,class F> inline void iter(const int* a,int bottom,int b,
                                         int lo,int hi,int idx,F& visit) {
    int low=max(0,lo-b-(a[1]-bottom)), high=min(a[0]-a[1],hi-b);
    for(int v=low;v<=high;++v) {
        int j=idx+C[a[0]-v+H-1][H];
        if constexpr(H==1) visit(b+v,j);
        else iter<H-1>(a+1,bottom,b+v,lo,hi,j,visit);
    }
}
template<class F> void children(const int* a,int r,int lo,int hi,F& visit) {
    int bot=a[r-1];
    if(bot>hi || a[0]<lo) return;
    #define CASE(H) case H+1: iter<H>(a,bot,bot,lo,hi,0,visit); break
    switch(r) {
        CASE(1); CASE(2); CASE(3); CASE(4); CASE(5);
        CASE(6); CASE(7); CASE(8); CASE(9); CASE(10);
        default: abort();
    }
    #undef CASE
}
void search(const vector<Entry>& e,int r,int T,int prev) {
    ++nodes;
    if(T<r*prev) return;
    if(r==1) {
        for(auto x:e) if(x.c<0) {
            ++negLeaves;
            cout<<"NEGATIVE k="<<degree<<" alpha="<<T;
            for(int j=n-2;j>=0;--j) cout<<","<<smallest[j];
            cout<<" c="<<x.c<<endl;
        }
        return;
    }
    int hi=min(M,T/r);
    auto& S=slots[r];
    if(S.empty()) S.assign(C[M+r-1][r-1],empty_slot);
    vector<int> touched[M+1];
    for(auto x:e) {
        int a[n]; unrank(x.index,r,a);
        auto visit=[&](int b,int idx) {
            // At this node the child shape determines b=T-|child|.
            I& slot=S[idx];
            if(slot==empty_slot) {
                slot=x.c;
                touched[b].push_back(idx);
            } else slot=add(slot,x.c);
        };
        children(a,r,prev,hi,visit);
    }
    for(int b=prev;b<=hi;++b) {
        bool negative=false;
        for(int i:touched[b]) if(S[i]<0) {negative=true; break;}
        vector<Entry> next;
        if(negative) next.reserve(touched[b].size());
        for(int i:touched[b]) {
            if(negative && S[i]) next.push_back({i,S[i]});
            S[i]=empty_slot;
        }
        if(!negative) {++prunes; continue;}
        smallest[n-r]=b;
        search(next,r-1,T-b,b);
    }
}
int main() {
    for(int i=0;i<32;++i) {
        C[i][0]=1;
        for(int j=1;j<=min(i,11);++j) C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    FILE* f=fopen("low.bin","rb"); if(!f) return 2;
    Row row;
    while(fread(&row,sizeof(row),1,f)==1) {
        int a[n],b[n]; U u=row.key;
        for(int i=n-1;i>=0;--i,u>>=5) a[i]=u&31;
        int idx=indexOf(a,n); unrank(idx,n,b);
        if(!equal(a,a+n,b)) abort();
        for(int j=0;j<4;++j) if(row.v[j]) root[j].push_back({idx,row.v[j]});
    }
    if(ferror(f)) return 3;
    fclose(f);
    for(degree=11;degree<=14;++degree) {
        nodes=prunes=negLeaves=0;
        search(root[degree-11],n,110,0);
        cout<<"rank 11 exhausted k="<<degree<<" expanded="<<nodes
            <<" pruned="<<prunes<<" negative="<<negLeaves<<endl;
    }
}
''')
subprocess.run(["g++","-O3","-std=c++17","finish.cpp","-o","finish"],check=True)
subprocess.run(["./finish"],check=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```

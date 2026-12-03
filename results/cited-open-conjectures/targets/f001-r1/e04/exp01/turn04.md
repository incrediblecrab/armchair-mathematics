```python
import subprocess, time
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import numpy as np

start = time.monotonic()
n, N, B = 10, 45, 1 << 64
def pack(xs):
    a = 0
    for x in xs:
        a = (a << 5) | x
    return a

def decode(p, N):
    row = []
    for _ in range(N+1):
        a = p & (B-1)
        if a >= B//2:
            a -= B
        row.append(a)
        p = (p-a) >> 64
    assert not p
    return row

def step(D, r):
    # Prepend part 2r; choosing j tail variables gives t^j e_j.
    # Vertical Pieri followed by straightening the prepended alternant row.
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

D = {0:1}
for r in range(1,n):
    D = step(D,r)
    if r == 5:
        assert decode(D[pack((6,6,6,4,4,4))],15) == [0]*8+[1,2,3,-1]+[0]*4
assert len(D) == 135670
with open("rows.bin","wb") as fd:
    keys = sorted(D)
    for i in range(0,len(keys),2048):
        np.array([[m]+decode(D[m],N) for m in keys[i:i+2048]],dtype=np.int64).tofile(fd)
del D, keys
print("rank 10 Schur expansion ready",round(time.monotonic()-start,2),flush=True)

Path("rank.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I=int64_t; using U=uint64_t; using W=__int128_t;
constexpr int n=10, M=18, d=9, N=45;
constexpr I empty_slot=numeric_limits<I>::min();
struct Row { U key; I v[N+1]; };
struct Entry { int index; I c; };
vector<Row> rows;
int C[32][12], smallest[12], degree;
vector<I> slots[12],memo[12];
U nodes,prunes,negLeaves;
I add(I x,I y) {
    I s;
    if(__builtin_add_overflow(x,y,&s) || s==empty_slot) throw overflow_error("signed count");
    return s;
}
string decimal(W x) {
    string s;
    do {s.push_back('0'+int(x%10)); x/=10;} while(x);
    reverse(s.begin(),s.end());
    return s;
}
void unpack(U u,int r,int* a) {
    for(int i=r-1;i>=0;--i,u>>=5) a[i]=u&31;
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
// Lower-row part i is a[i]-v. The residual removal capacities
// telescope to a[i+1]-bottom. Encode the child by its combinadic index.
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
        CASE(6); CASE(7); CASE(8); CASE(9);
        default: abort();
    }
    #undef CASE
}
I central(const int* a,int r) {
    if(r==2) return a[1]<=d && d<=a[0];
    I total=0;
    auto& m=memo[r-1];
    auto visit=[&](int,int idx) {
        I& k=m[idx];
        if(!k) {
            int v[n]; unrank(idx,r-1,v);
            k=central(v,r-1);
            // Every partition of (r-1)d of length <=r-1 dominates the rectangle.
            if(k<=0) abort();
        }
        total=add(total,k);
    };
    children(a,r,d,d,visit);
    return total;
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
    int hi=T/r;
    auto& S=slots[r];
    if(S.empty()) S.assign(C[M+r-1][r-1],empty_slot);
    vector<int> touched[M+1];
    for(auto x:e) {
        int a[n]; unrank(x.index,r,a);
        auto visit=[&](int b,int idx) {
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
int main(int argc,char** argv) {
    for(int i=0;i<32;++i) {
        C[i][0]=1;
        for(int j=1;j<=min(i,11);++j) C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    FILE* f=fopen("rows.bin","rb"); if(!f) return 2;
    Row row;
    while(fread(&row,sizeof(row),1,f)==1) rows.push_back(row);
    if(ferror(f) || rows.size()!=135670) return 3;
    fclose(f);
    if(argc==2 && string(argv[1])=="central") {
        for(int h=2;h<n;++h) memo[h].resize(C[M+h][h]);
        W P[N+1]{},Q[N+1]{};
        for(auto& x:rows) {
            int a[n]; unpack(x.key,n,a);
            I k=central(a,n);
            if(k<=0) abort();
            for(int j=0;j<=N;++j) {
                W v=W(k)*x.v[j];
                W& acc=v<0?Q[j]:P[j];
                if(__builtin_add_overflow(acc,v<0?-v:v,&acc))
                    throw overflow_error("central total");
            }
        }
        for(int j=0;j<=N;++j) cout<<j<<" "<<decimal(P[j])<<" "<<decimal(Q[j])<<"\n";
        return 0;
    }
    vector<int> indices;
    for(auto& row:rows) {
        int a[n],b[n]; unpack(row.key,n,a);
        int i=indexOf(a,n); unrank(i,n,b);
        if(!equal(a,a+n,b)) abort();
        indices.push_back(i);
    }
    for(degree=0;degree<=N;++degree) {
        vector<Entry> e;
        bool neg=false;
        for(size_t i=0;i<rows.size();++i) if(I c=rows[i].v[degree]) {
            e.push_back({indices[i],c});
            neg|=c<0;
        }
        if(!neg) continue;
        nodes=prunes=negLeaves=0;
        search(e,n,n*d,0);
        cout<<"exhausted k="<<degree<<" root-support="<<e.size()
            <<" expanded="<<nodes<<" pruned="<<prunes<<" negative="<<negLeaves<<endl;
    }
    cout<<"rank 10 complete"<<endl;
}
''')
subprocess.run(["g++","-O3","-std=c++17","rank.cpp","-o","rank"],check=True)
out=subprocess.check_output(["./rank","central"],text=True)
central=[tuple(map(int,line.split())) for line in out.splitlines()]
assert len(central)==N+1
k,p,q=max((row for row in central if row[1]),key=lambda row:Fraction(row[2],row[1]))
print("rank 10 central largest Q/P",Fraction(q,p),"k",k,"P",p,"Q",q,"net",p-q,
      "negative degrees",[j for j,a,b in central if a<b],
      "elapsed",round(time.monotonic()-start,2),flush=True)
subprocess.run(["./rank","search"],check=True)
```

```python
# Self-contained: rebuild the Schur expansion in this run.
import time, subprocess
from pathlib import Path
from functools import lru_cache
import numpy as np

start = time.monotonic()
n = 10
N = n*(n-1)//2
B = 1 << 64
def pack(xs):
    a = 0
    for x in xs:
        a = (a << 5) | x
    return a

def decode(p, N):
    row = []
    for _ in range(N+1):
        a = p % B
        if a >= B//2:
            a -= B
        row.append(a)
        p = (p-a)//B
    assert p == 0
    return row

def step(D, r):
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
    for i in range(0,len(keys),4096):
        np.array([[m]+decode(D[m],N) for m in keys[i:i+4096]],dtype=np.int64).tofile(fd)
del D,keys
print("rank 10 Schur rows ready",round(time.monotonic()-start,2),flush=True)

Path("run.cpp").write_text(r'''
#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using U=uint64_t;
using I=int64_t;
constexpr int n=10, M=18, N=45, d=9;
struct Row { U key; I v[N+1]; };
struct Entry { U key; I c; };
vector<Row> rows;
int C[32][12], pathsmall[12],degree;
vector<I> sums[12];
unordered_map<U,I> memo[12];
uint64_t nodes,prunes,negLeaves;
I add(I x,I y) {
    I s;
    if(__builtin_add_overflow(x,y,&s) || s==INT64_MIN) throw overflow_error("signed count");
    return s;
}
void unpack(U u,int r,int* a) {
    for(int i=r-1;i>=0;--i,u>>=5) a[i]=u&31;
}

// b is the weight removed, initially the mandatory bottom part.
// At position i, v ranges from 0 to a[i]-a[i+1]. The remaining
// capacities telescope, so every generated child satisfies lo <= b <= hi.
template<class F> void children(const int* a,int r,int i,int b,int lo,int hi,
                                 U key,int idx,F& visit) {
    if(i==r-1) { visit(b,key,idx); return; }
    int h=r-1-i;
    int v0=max(0,lo-b-(a[i+1]-a[r-1]));
    int v1=min(a[i]-a[i+1],hi-b);
    for(int v=v0;v<=v1;++v) {
        int z=a[i]-v;
        children(a,r,i+1,b+v,lo,hi,(key<<5)|z,idx+C[z+h-1][h],visit);
    }
}
I central(U key,int r) {
    if(r==1) return key==d;
    auto& m=memo[r];
    if(r<n) {
        auto it=m.find(key);
        if(it!=m.end()) return it->second;
    }
    int a[n]; unpack(key,r,a);
    I s=0;
    auto visit=[&](int,U u,int){s=add(s,central(u,r-1));};
    children(a,r,0,a[r-1],d,d,0,0,visit);
    if(r<n) m.emplace(key,s);
    return s;
}

void search(const vector<Entry>& e,int r,int T,int prev) {
    ++nodes;
    if(T<r*prev) return;
    if(r==1) {
        for(auto x:e) if(x.c<0) {
            ++negLeaves;
            cout<<"NEGATIVE k="<<degree<<" alpha="<<T;
            for(int j=n-r-1;j>=0;--j) cout<<","<<pathsmall[j];
            cout<<" c="<<x.c<<endl;
        }
        return;
    }
    int hi=T/r;
    auto& S=sums[r];
    if(S.empty()) S.assign(C[M+r-1][r-1],INT64_MIN);
    // Combinadic index is injective on the child partitions in the box.
    vector<pair<int,U>> touched[M+1];
    for(auto x:e) {
        int a[n]; unpack(x.key,r,a);
        if(a[r-1]>hi || a[0]<prev) continue;
        auto visit=[&](int b,U u,int index) {
            I& slot=S[index];
            if(slot==INT64_MIN) {
                slot=x.c;
                touched[b].emplace_back(index,u);
            } else slot=add(slot,x.c);
        };
        children(a,r,0,a[r-1],prev,hi,0,0,visit);
    }
    for(int b=prev;b<=hi;++b) {
        bool negative=false;
        for(auto [i,u]:touched[b]) if(S[i]<0) {negative=true; break;}
        vector<Entry> next;
        if(negative) next.reserve(touched[b].size());
        for(auto [i,u]:touched[b]) {
            if(negative && S[i]) next.push_back({u,S[i]});
            S[i]=INT64_MIN;
        }
        if(!negative) {++prunes; continue;}
        pathsmall[n-r]=b;
        search(next,r-1,T-b,b);
    }
}
int main() {
    for(int i=0;i<32;++i) {
        C[i][0]=1;
        for(int j=1;j<=min(i,11);++j) C[i][j]=(i?C[i-1][j-1]+C[i-1][j]:0);
    }
    FILE* f=fopen("rows.bin","rb"); if(!f) return 2;
    Row row;
    while(fread(&row,sizeof(row),1,f)==1) rows.push_back(row);
    if(ferror(f) || rows.size()!=135670) return 3;
    fclose(f);
    Z P[N+1]{},Q[N+1]{};
    for(auto& x:rows) {
        I K=central(x.key,n);
        if(!K) return 4;
        for(int k=0;k<=N;++k) {
            if(x.v[k]>0) P[k]+=Z(K)*x.v[k];
            if(x.v[k]<0) Q[k]-=Z(K)*x.v[k];
        }
    }
    for(auto& m:memo) unordered_map<U,I>().swap(m);
    int best=0;
    for(int k=0;k<=N;++k) if(Q[k]*P[best]>Q[best]*P[k]) best=k;
    cout<<"central max Q/P: k="<<best<<" Q="<<Q[best]<<" P="<<P[best]
        <<" net="<<P[best]-Q[best]<<endl;
    int complete=0;
    for(degree=0;degree<=N;++degree) {
        if(Q[degree]==0) continue;
        vector<Entry> e;
        for(auto& x:rows) if(x.v[degree]) e.push_back({x.key,x.v[degree]});
        nodes=prunes=negLeaves=0;
        search(e,n,90,0);
        cout<<"exhausted k="<<degree<<" root-support="<<e.size()
            <<" expanded="<<nodes<<" pruned="<<prunes<<" negative="<<negLeaves<<endl;
        ++complete;
    }
    cout<<"rank 10 complete: searched "<<complete<<" negative-Schur degrees"<<endl;
}
''')
subprocess.run(["g++","-O3","-std=c++17","run.cpp","-o","run"],check=True)
subprocess.run(["./run"],check=True)
```

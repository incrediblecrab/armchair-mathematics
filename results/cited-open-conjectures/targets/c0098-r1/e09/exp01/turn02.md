```python
import os, platform, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="p37profiles_"))
src = work / "profiles.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
#if defined(__SSE2__)
#include <emmintrin.h>
#endif
using namespace std;
using U = uint64_t;
struct alignas(16) Curve { unsigned char a[16]{}; };
inline Curve join(Curve a, Curve b) {
#if defined(__SSE2__)
    Curve z;
    _mm_store_si128((__m128i*)z.a,_mm_max_epu8(_mm_load_si128((const __m128i*)a.a),_mm_load_si128((const __m128i*)b.a)));
    return z;
#else
    for(int i=0;i<16;i++) a.a[i]=max(a.a[i],b.a[i]); return a;
#endif
}
inline int cost(Curve a) {
#if defined(__SSE2__)
    __m128i x=_mm_sad_epu8(_mm_load_si128((const __m128i*)a.a),_mm_setzero_si128());
    return _mm_cvtsi128_si32(x)+_mm_cvtsi128_si32(_mm_srli_si128(x,8));
#else
    return accumulate(a.a,a.a+16,0);
#endif
}
struct Shape { int n,len; array<int,8> h{}; };
int k,r,N,E,K[37][37],D[12],capn[12],suffix[13],block[12],pick[12],gt[12];
U nb,passed,pops,unlabelled,labelled;
vector<Shape> all;
struct Group {int d; vector<Shape> opt; int lo[38]{};};
vector<Group> groups;
struct Matrix { int stride; vector<Curve> val; };
Matrix mat[12][12];
unordered_set<U> popkeys;
ofstream r3;
void shapes(Shape h,int used,int hi) {
    if(used) all.push_back(h);
    if(used==k) return;
    for(int j=1;j<=min(hi,N-h.n);j++) {
        Shape z=h; z.n+=j; z.h[used]=j; z.len=used+1; shapes(z,used+1,j);
    }
}
Curve paircurve(const Shape& a,const Shape& b,int di,int dj,const array<int,16>& sub) {
    Curve z;
    if(max({a.n,b.n,a.n+b.n-k})>36-di-dj) {z.a[0]=100;return z;}
    for(int i=0;i<a.len;i++) for(int j=0;j<b.len;j++)
        z.a[i+j]=max<int>(z.a[i+j],K[a.h[i]][b.h[j]]);
    for(int j=a.len+b.len-3;j>=0;j--) z.a[j]=max(z.a[j],z.a[j+1]);
    for(int j=0;j<a.len+b.len-1;j++) z.a[j]=max(0,int(z.a[j])-sub[j]);
    return z;
}
void dfs(int i,int rem,Curve bound,int rep,U weight,U pk) {
    const Group& G=groups[gt[i]];
    int lower=max(1,rem-suffix[i+1]), upper=min(capn[i],rem-(r-1-i));
    if(i+1==r) lower=upper=rem;
    if(lower>upper || lower>capn[i] || upper<1) return;
    int start=G.lo[lower], finish=G.lo[upper+1];
    if(block[i]) start=max(start,pick[i-1]);
    for(int a=start;a<finish;a++) {
        const Shape& h=G.opt[a];
        if((block[i]+1<r && i+1<r && D[i+1]==D[i]) && h.n>rem-h.n-(r-2-i)) break;
        Curve b=bound;
        for(int j=0;j<i;j++) {
            const Matrix& M=mat[gt[j]][gt[i]];
            b=join(b,M.val[pick[j]*M.stride+a]);
        }
        if(cost(b)>E) continue;
        pick[i]=a;
        int nrep=(block[i] && a==pick[i-1])?rep+1:1;
        U w=weight*(block[i]+1)/nrep;
        U key=pk|(U(1)<<(N-rem+h.n));
        if(i+1==r) {
            unlabelled++; labelled+=w; popkeys.insert(key);
        } else dfs(i+1,rem-h.n,b,nrep,w,key);
    }
}
void test() {
    nb++; E=36-accumulate(D,D+r,0);
    int caps=0;
    for(int i=0;i<r;i++) {
        int b=min(k,D[i]-k+1);
        int c=min(N-r+1,E+(r-2)*b);
        for(int j=0;j<r;j++) if(i!=j) c=min(c,36-D[i]-D[j]);
        if(D[i]==k) c=min(c,gcd(k-1,36));
        if(c<1) return;
        capn[i]=c; caps+=c;
    }
    if(caps<N) return;
    groups.clear();
    for(int i=0;i<r;i++) {
        block[i]=(i && D[i-1]==D[i])?block[i-1]+1:0;
        if(!block[i]) {
            Group G; G.d=D[i];
            int b=min(k,D[i]-k+1), nmin=max(1,N-(caps-capn[i]));
            for(const Shape& h:all) {
                if(h.n>capn[i]) break;
                if(h.n<nmin || h.len>b) continue;
                int source=0;
                for(int s=0;s<h.len;s++) source+=max(0,h.h[s]-(r-2));
                if(source<=E) G.opt.push_back(h);
            }
            if(G.opt.empty()) return;
            int at=0;
            for(int n=0;n<38;n++) {
                while(at<int(G.opt.size()) && G.opt[at].n<n) at++;
                G.lo[n]=at;
            }
            groups.push_back(move(G));
        }
        gt[i]=int(groups.size())-1;
    }
    suffix[r]=0;
    for(int i=r-1;i>=0;i--) {
        capn[i]=groups[gt[i]].opt.back().n;
        suffix[i]=suffix[i+1]+capn[i];
    }
    if(suffix[0]<N) return;
    set<pair<int,int>> built;
    for(int i=0;i<r;i++) for(int j=i+1;j<r;j++) {
        int x=gt[i],y=gt[j];
        if(!built.emplace(x,y).second) continue;
        const auto &A=groups[x].opt,&B=groups[y].opt;
        array<int,16> sub{};
        for(int t=0;t<2*k-1;t++)
            for(int u=0;u<r;u++) sub[t]+=(u!=i && u!=j && D[u]>=t+1);
        Matrix& M=mat[x][y]; M.stride=B.size(); M.val.resize(A.size()*B.size());
        for(size_t a=0;a<A.size();a++) for(size_t b=0;b<B.size();b++)
            M.val[a*B.size()+b]=paircurve(A[a],B[b],D[i],D[j],sub);
    }
    popkeys.clear(); U before=unlabelled;
    dfs(0,N,Curve{},0,1,0);
    if(!popkeys.empty()) {
        passed++; pops+=popkeys.size();
        if(r==3) r3<<k<<" "<<D[0]<<" "<<D[1]<<" "<<D[2]<<" "<<E<<" "<<popkeys.size()<<" "<<unlabelled-before<<"\n";
    }
}
void budgets(int i,int lo,int money) {
    if(i==r) {test();return;}
    for(int d=lo;d<=money/(r-i);d++) {D[i]=d;budgets(i+1,d,money-d);}
}
int main(int argc,char**argv) {
    int high=argc>1?atoi(argv[1]):8, low=argc>2?atoi(argv[2]):3;
    r3.open(argv[3]);
    for(int x=1;x<=36;x++) for(int y=1;y<=36;y++) {
        K[x][y]=36;
        for(int q=1;q<=36;q++) if(36%q==0)
            K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
    }
    cout<<"k r | all_d surviving_d surviving_(d,n) canonical_profiles profiles_labelled_within_equal_d | seconds\n";
    for(k=high;k>=low;k--) {
        N=37-k; all.clear(); shapes(Shape{},0,N);
        sort(all.begin(),all.end(),[](const Shape&a,const Shape&b){return a.n!=b.n?a.n<b.n:a.h<b.h;});
        for(r=3;r<=36/k;r++) {
            auto t=chrono::steady_clock::now();
            nb=passed=pops=unlabelled=labelled=0; budgets(0,k,36);
            cout<<k<<" "<<r<<" | "<<nb<<" "<<passed<<" "<<pops<<" "<<unlabelled<<" "<<labelled<<" | "
                <<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
            r3.flush();
        }
    }
}
''')
exe = work / "profiles"
subprocess.run(["g++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
print("workspace", work, "architecture", platform.machine(), flush=True)
try:
    proc = subprocess.run([str(exe),"8","3",str(work/"r3.txt")],
                          stdout=subprocess.PIPE, text=True, timeout=272, check=True)
    print(proc.stdout, end="")
except subprocess.TimeoutExpired as e:
    print((e.stdout or b"").decode(), "PARTIAL: reached time limit")
print("last r=3 survivor rows (k,d1,d2,d3,E,populations,profiles):")
print("\n".join((work/"r3.txt").read_text().splitlines()[-8:]))
```

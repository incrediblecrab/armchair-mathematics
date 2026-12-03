```python
# Finish the zero-dimensional c=7 cases. A full-rank set of six
# pair-sum relations gives normalized n <= 2^6: each row is a sum
# of two directed incidence rows, whose square minors are 0,+1,-1.
# The path/cycle templates of turn 9 impose just equality of directed
# differences, so their zero-dimensional strata obey this bound too.
#
# For each n <= 64 and each nonzero difference occurring >=4 times,
# an affine map sends that difference to d=gcd(difference,n) and
# one occurrence to (0,d). Enumerate the five remaining points.
# Translation and unit multiplication are the only orbit reductions.
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using Count = unsigned long long;
int n;
U full, permuted[64][64];
vector<int> units;
unordered_set<U> seen;
Count stats[7], totals[7];

int pc(U x) { return __builtin_popcountll(x); }
int low(U x) { return __builtin_ctzll(x); }
U bit(int i) { return U(1)<<i; }
U rot(U x,int t) {
    return t ? ((x<<t)&full)|(x>>(n-t)) : x;
}
U translation_key(U x) {
    U best=~U(0);
    for(U p=x;p;p&=p-1) {
        int i=low(p);
        best=min(best,i?rot(x,n-i):x);
    }
    return best;
}
bool basis(U C,const array<int,7>& points) {
    array<array<int,7>,64> inc{};
    for(int i=0;i<n;++i)
        for(int j=0;j<7;++j) inc[i][j]=(i-points[j]+n)%n;
    vector<int> free;
    array<int,64> fixed{};
    for(int j=0;j<7;++j) fixed[points[j]]=1<<j;
    for(int i=0;i<n;++i) if(!fixed[i]) free.push_back(i);
    mt19937_64 rng(C ^ (U(n)*0x9e3779b97f4a7c15ULL));
    for(int trial=0;trial<64;++trial) {
        array<array<unsigned char,128>,64> spans{};
        array<int,64> len, col=fixed;
        len.fill(1);
        auto add=[&](int i,int v) {
            for(int t:inc[i]) {
                int k=len[t];
                assert(k<128);
                for(int j=0;j<k;++j) spans[t][k+j]=spans[t][j]^v;
                len[t]=2*k;
            }
        };
        for(int i:points) add(i,col[i]);
        shuffle(free.begin(),free.end(),rng);
        bool ok=true;
        for(int i:free) {
            bool bad[128]={};
            for(int t:inc[i])
                for(int j=0;j<len[t];++j) bad[spans[t][j]]=true;
            int choices[127],k=0;
            for(int v=1;v<128;++v) if(!bad[v]) choices[k++]=v;
            if(!k) { ok=false; break; }
            col[i]=choices[rng()%k];
            add(i,col[i]);
        }
        if(ok) {
            // Independent Gaussian-elimination verification.
            for(int t=0;t<n;++t) {
                int piv[7]={},rank=0;
                for(int j:points) {
                    int v=col[(j+t)%n];
                    for(int k=6;k>=0;--k) if(v&(1<<k)) {
                        if(piv[k]) v^=piv[k];
                        else { piv[k]=v; ++rank; break; }
                    }
                }
                assert(rank==7);
            }
            return true;
        }
    }
    return false;
}
void inspect(U C) {
    ++stats[0];
    U tag=translation_key(C);
    if(seen.count(tag)) return;
    array<int,7> pt;
    int g=n,j=0;
    for(U p=C;p;p&=p-1) { int i=low(p); pt[j++]=i; g=gcd(g,i); }
    assert(j==7);
    if(g!=1) return;
    for(int a:units) {
        U x=0;
        for(int i:pt) x|=permuted[a][i];
        seen.insert(translation_key(x));
    }
    ++stats[1];
    // h indexes a local hole in C. W[h] is its exact shift mask;
    // loc[h] is its actual point set. Only multiple-witness holes
    // are needed, since a singleton mask forces a common star.
    U W[128],loc[128],one[7]={};
    for(int i=0;i<7;++i) for(int x:pt) one[i]|=bit((pt[i]-x+n)%n);
    W[0]=full; loc[0]=0;
    int count[8]={1},rmax[8]={};
    for(int h=1;h<128;++h) {
        int i=low(h),p=h&(h-1),k=pc(h);
        W[h]=W[p]&one[i]; loc[h]=loc[p]|bit(pt[i]);
        int r=pc(W[h]);
        if(r>=2) { ++count[k]; rmax[k]=max(rmax[k],r); }
    }
    for(int k=1;k<=7;++k) count[k]+=count[k-1];
    // Anchor a largest selected hole h into C. Its r windows each
    // offer count[k] candidates and all share the 2^k subholes of h.
    auto upper=[&](int r,int k) {
        return (1<<k)+r*(count[k]-(1<<k));
    };
    bool hard=false;
    for(int k=1;k<=7;++k)
        if(rmax[k]>=2 && upper(rmax[k],k)>128) hard=true;
    if(!hard) { ++stats[2]; return; }
    hard=false;
    for(int h=1;h<128 && !hard;++h) {
        int r=pc(W[h]),k=pc(h);
        if(r<2 || upper(r,k)<=128) continue;
        unordered_set<U> cand;
        for(U ts=W[h];ts && !hard;ts&=ts-1) {
            int t=low(ts);
            for(int y=0;y<128;++y) if(pc(y)<=k && pc(W[y])>=2) {
                cand.insert(rot(loc[y],t));
                if(cand.size()>128) { hard=true; break; }
            }
        }
    }
    if(!hard) { ++stats[3]; return; }
    // A basis on each C+t colors all compatible distinct holes
    // differently by their column XOR, so at most 128 are selected.
    if(basis(C,pt)) { ++stats[4]; return; }
    if(n<=22 && n>=11) { ++stats[5]; return; } // exact turns 1-2
    ++stats[6];
    printf("NEED_MASK_SEARCH n=%d C=",n);
    for(int i:pt) printf(" %d",i);
    puts(""); fflush(stdout);
}
int main() {
    for(n=7;n<=64;++n) {
        full=~U(0)>>(64-n);
        units.clear(); seen.clear(); fill(stats,stats+7,0);
        for(int a=1;a<n;++a) if(gcd(a,n)==1) {
            units.push_back(a);
            for(int i=0;i<n;++i) permuted[a][i]=bit((a*i)%n);
        }
        for(int d=1;d<n;++d) if(n%d==0) {
            vector<U> v;
            for(int i=1;i<n;++i) if(i!=d) v.push_back(bit(i));
            int m=v.size();
            U fixed=1|bit(d);
            for(int i=0;i<m-4;++i) for(int j=i+1;j<m-3;++j) {
                U a=fixed|v[i]|v[j];
                for(int k=j+1;k<m-2;++k) for(int l=k+1;l<m-1;++l) {
                    U b=a|v[k]|v[l];
                    for(int s=l+1;s<m;++s) {
                        U C=b|v[s];
                        if(pc(C&rot(C,d))>=4) inspect(C);
                    }
                }
            }
        }
        assert(stats[1]==stats[2]+stats[3]+stats[4]+stats[5]+stats[6]);
        for(int i=0;i<7;++i) totals[i]+=stats[i];
        if(n%4==0 || stats[6]) {
            printf("through %d cumulative",n);
            for(Count v:totals) printf(" %llu",v);
            puts(""); fflush(stdout);
        }
    }
    puts("counts: raw placements, normalized affine classes, shared-subhole bound, "
         "exact candidate-union bound, verified XOR basis, prior exact result, unresolved");
    puts(totals[6] ? "FINITE_CASES_NOT_CLOSED" : "C7_FINITE_CASES_CLOSED_ALPHA_128_SURPLUS_0");
}
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No native C++ accelerator; finite c=7 cases not tested in this run.")
else:
    with tempfile.TemporaryDirectory() as td:
        file, exe = Path(td)/"finite.cpp", Path(td)/"finite"
        file.write_text(src, encoding="ascii")
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(file),"-o",str(exe)],
                       check=True, timeout=40)
        subprocess.run([str(exe)],check=True,timeout=245)
```

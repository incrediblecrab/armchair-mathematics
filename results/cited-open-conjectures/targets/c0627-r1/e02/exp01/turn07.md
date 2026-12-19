```python
import itertools
import math
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

# Global pruning for the unfinished 16-cell layer. Write each actual cap as
# 4*H + 2*X + O (binary digits). For Y contained in X, |Y|=j, with even
# coordinate sum, try selecting 2 copies of Y and 4 copies of Z contained in H.
# Y and Z may overlap. We need |Z|=(24-j)/2 and xor(Z)=sum(Y)/2 modulo 2.
# This gives an integral flow at q=8, without restricting either margin scalar.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t;
using T=uint64_t;
using V=array<int,7>; // j=4,6,...,16
int pc(U x){return __builtin_popcount(x);}
int pos(U x){return __builtin_ctz(x);}
int card(T x){return __builtin_popcountll(x);}
T shiftxor(T x,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=pos(t),d=1<<i;
        x=((x&low[i])<<d)|((x>>d)&low[i]);}
    return x;
}
int main(){
    int A[5]={0,6,5,3,7},g[25];U coords[6]={};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(g[i]>>k&1)coords[k]|=1u<<i;
    }
    using Perm=array<array<U,32>,5>;
    vector<Perm> perms;
    array<int,3>a={1,2,3};
    do{array<int,3>b={1,2,3};
        do{array<int,5>r={0,a[0],a[1],a[2],4},c={0,b[0],b[1],b[2],4};
            for(int t=0;t<2;t++){
                Perm z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=pos(m);
                    z[i][m]=z[i][m&(m-1)]|(1u<<(t?5*c[j]+r[i]:5*r[i]+c[j]));
                }
                perms.push_back(z);
            }
        }while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    vector<unsigned char> seen(1u<<25);
    vector<V> frontier[17];
    map<V,long long> hclasses[17];
    long long even[17]={},total[17]={},orbits[17]={};
    for(U m=0;m<(1u<<25);m++){
        if(seen[m])continue;
        int n=pc(m);if(n>16)continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        total[n]+=w;orbits[n]++;

        // Kernel of the seven binary equations (even length and six coordinates).
        int piv[7]={};U repr[7]={},basis[25];int dim=0;
        T sums[17]={1};int processed=0;
        for(U e=m;e;e&=e-1){
            int i=pos(e),col=g[i]|64;U word=1u<<i;
            while(col){
                int k=31-__builtin_clz(col);
                if(!piv[k]){piv[k]=col;repr[k]=word;break;}
                col^=piv[k];word^=repr[k];
            }
            if(!col)basis[dim++]=word;
            if(n>=11)
                for(int j=processed+1;j>=1;j--)sums[j]|=shiftxor(sums[j-1],g[i]);
            processed++;
        }
        if(n>=11){
            if(sums[12]&1)even[n]+=w;
            else{
                V sizes{};
                for(int k=0;k<7;k++)sizes[k]=card(sums[10-k]);
                hclasses[n][sizes]+=w;
            }
        }
        T targets[7]={};U y=0;
        for(int i=1;i<(1<<dim);i++){
            y^=basis[pos(i)];int j=pc(y);
            if(j<4 || j>16 || (j&1))abort();
            int target=0;
            for(int k=0;k<6;k++){
                int v=pc(y&coords[k]);if(v&1)abort();
                target|=((v>>1)&1)<<k;
            }
            targets[(j-4)/2]|=T(1)<<target;
        }
        V cnt{};for(int k=0;k<7;k++)cnt[k]=card(targets[k]);
        auto le=[](const V&a,const V&b){
            for(int k=0;k<7;k++)if(a[k]>b[k])return false;
            return true;
        };
        auto &f=frontier[n];bool redundant=false;
        for(auto &z:f)if(le(z,cnt)){redundant=true;break;}
        if(!redundant){
            f.erase(remove_if(f.begin(),f.end(),[&](const V&z){return le(cnt,z);}),f.end());
            f.push_back(cnt);
        }
    }
    for(int n=0;n<=16;n++)
        printf("X %d %lld %lld %zu\n",n,total[n],orbits[n],frontier[n].size());
    for(int h=11;h<=16;h++){
        printf("H %d %lld %zu\n",h,even[h],hclasses[h].size());
        for(int x=0;x<=16;x++){
            long long covered=even[h];
            for(auto &kv:hclasses[h]){
                bool all=true;
                for(auto &f:frontier[x]){
                    bool hit=false;
                    for(int k=0;k<7;k++)if(f[k]+kv.first[k]>64){hit=true;break;}
                    if(!hit){all=false;break;}
                }
                if(all)covered+=kv.second;
            }
            printf("C %d %d %lld\n",h,x,covered);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "layers.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"layers.cc"), "-o", str(p/"layers")], check=True)
    lines = subprocess.check_output([str(p/"layers")], text=True, timeout=265).splitlines()

covered, ev = {}, {}
for line in lines:
    tag, *nums = line.split()
    a = list(map(int, nums))
    if tag == "X":
        n, count, orbits, fronts = a
        assert count == math.comb(25, n)
        if n >= 7:
            print("X size, labeled sets, orbits, minimal carry-size profiles:", *a)
    elif tag == "H":
        ev[a[0]] = a[1]
    else:
        h, x, count = a
        covered[h,x] = count
        assert ev[h] <= count <= math.comb(25,h)

def C(n,k):
    return math.comb(n,k) if 0 <= k <= n else 0

s = 16
tot = good = 0
for h in range(11,17):
    th = gh = 0
    detail = []
    for x in range(s+1):
        odd = 90-4*h-2*x
        per_H = 0
        for outside in range(s-h+1):
            ones = s-h-outside
            per_H += (C(h,x-outside)*C(25-h,outside)*C(25-h-outside,ones)
                      *C(h+outside,odd-ones))
        if not per_H:
            continue
        th += per_H*C(25,h)
        gh += per_H*covered[h,x]
        detail.append((x, C(25,h)-covered[h,x]))
    tot += th
    good += gh
    print("heavy", h, "even-only H", ev[h], "of", C(25,h),
          "remaining H by second-bit population", detail,
          "fine matrices certified", gh, "of", th)
independent = C(25,s)*sum((-1)**i*C(s,i)*C(90-s-7*i+s-1,s-1)
                          for i in range(s+1))
assert tot == independent
print("q=8, support=16, labeled cap matrices:", tot,
      "certified by the binary layers alone:", good, "not decided by this filter:", tot-good)
```

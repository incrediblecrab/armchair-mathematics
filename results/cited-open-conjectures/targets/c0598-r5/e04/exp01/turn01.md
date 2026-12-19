```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <tuple>
using namespace std;

int a[12]={}, p[5], codeword[5];
long long visited[6]={};
using Key=tuple<int,int,int>;
map<Key,array<long long,3>> totals;

bool path6(int end, unsigned avail, int len){
    if(len==6) return true;
    unsigned choices=avail&a[end];
    unsigned next=avail&~a[end];
    while(choices){
        int v=__builtin_ctz(choices);
        choices&=choices-1;
        if(path6(v,next,len+1)) return true;
    }
    return false;
}
bool bad(int n){
    for(int s=0;s<n;s++)
        if(path6(s,((1u<<n)-1)^(1u<<s),1)) return true;
    return false;
}
int refl(int z){
    if(z>=32) return 32+6-(z-32);
    int w=0;
    for(int j=0;j<5;j++) if(z&(1<<j)) w|=1<<(4-j);
    return w;
}
void record(){
    int overlap=0,touch=0,ends=0;
    for(int i=0;i<5;i++){
        overlap+=p[i]<6;
        touch|=(p[i]<6)||bool(a[p[i]]&28);
        ends|=bool(a[p[i]]&34);
    }
    auto &v=totals[{overlap,touch,ends}];
    v[0]++;
    array<int,5> base,other;
    copy(codeword,codeword+5,base.begin());
    int stabilizer=0;
    for(int flip=0;flip<2;flip++) for(int rev=0;rev<2;rev++){
        for(int i=0;i<5;i++){
            int t=base[rev?4-i:i];
            other[i]=flip?refl(t):t;
        }
        if(other<base) return;
        stabilizer+=other==base;
    }
    v[1]++;
    v[2]+=4/stabilizer;
}
void search(int d,int n){
    visited[d]++;
    if(d==5){record();return;}
    for(int t=0;t<=36;t++){
        if(t>=32 && t<34) continue;
        bool fresh=t<32;
        int v=fresh?n:t-32;
        unsigned nbr=fresh?(t<<1):a[v];
        if(fresh && d && p[d-1]>=6) nbr|=1u<<p[d-1];
        bool ok=true;
        for(int i=0;i<d;i++){
            if(p[i]==v || bool(nbr&(1u<<p[i]))!=(i==d-1)){
                ok=false;break;
            }
        }
        if(!ok) continue;
        p[d]=v; codeword[d]=t;
        if(!fresh){search(d+1,n);continue;}
        a[v]=nbr;
        for(unsigned b=nbr;b;b&=b-1) a[__builtin_ctz(b)]|=1u<<v;
        if(!bad(n+1)) search(d+1,n+1);
        for(unsigned b=nbr;b;b&=b-1) a[__builtin_ctz(b)]^=1u<<v;
        a[v]=0;
    }
}
int main(){
    for(int i=0;i<6;i++) a[i]=(1<<((i+1)%6))|(1<<((i+5)%6));
    assert(!bad(6));
    search(0,6);
    printf("P6-free ordered prefixes:");
    for(auto x:visited) printf(" %lld",x);
    puts("\noverlap touches234 sees1or5 labeled orbits orbit_weight");
    for(auto const& entry:totals){
        auto [o,t,e]=entry.first;
        auto v=entry.second;
        assert(v[0]==v[2]);
        printf("%d %d %d %lld %lld %lld\n",o,t,e,v[0],v[1],v[2]);
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "seed_count")
        subprocess.run([cc, "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        subprocess.run([exe], check=True, timeout=275)
else:
    print("No C++ compiler; use the Python/NumPy enumeration next.")
```

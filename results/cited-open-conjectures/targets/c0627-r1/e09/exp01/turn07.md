```python
import shutil, subprocess, tempfile
from pathlib import Path

# Strengthen the reserved-packet test. Reserve four half-terms on every
# H={B>=2} cell, but allow taking 0, 2, OR 4 of them. The residual
# 84-4h half-terms are still treated as completely arbitrary.
# Use only the 72 actual label symmetries: the new carries use lifts mod 4.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using K=uint32_t;
using U=uint64_t;
using F=array<U,19>;
using Bits=array<U,5>;
K bit(K x){return x&-x;}
int ix(K x){return __builtin_ctz(x);}
int pc(K x){return __builtin_popcount(x);}
const int A[5]={0,3,5,6,7};
int label(int k){return 8*A[k/5]+A[k%5];}
U translate(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,
        0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,
        0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}
    return x;
}
F ordinary(K H){
    F f={1};int h=0;
    for(;H;H-=bit(H)){
        int a=label(ix(H));++h;
        for(int w=h;w;--w)f[w]|=translate(f[w-1],a);
    }
    return f;
}
// P is exactly the set on which two reserved terms are used.
// Its cardinality and all six coordinate sums must be even. Enumerate
// this binary kernel; on H\P choose any subset of four-term packets.
void split(K H,F&f){
    int piv[7]={};K repr[7]={};vector<K> dep;
    for(K t=H;t;t-=bit(t)){
        K p=bit(t);int a=64|label(ix(p));
        while(a){
            int i=31-__builtin_clz(a);
            if(!piv[i]){piv[i]=a;repr[i]=p;break;}
            a^=piv[i];p^=repr[i];
        }
        if(!a)dep.push_back(p);
    }
    K P=0;
    for(K g=1;g<(1u<<dep.size());g++){
        P^=dep[ix(g)];int m=pc(P)/2;
        int odd=0,carry=0;
        for(K t=P;t;t-=bit(t)){
            int a=label(ix(t));carry^=odd&a;odd^=a;
        }
        assert(!odd&&pc(P)==2*m);
        F b=ordinary(H^P);
        for(int w=0;w<=pc(H^P);w++)f[m+w]|=translate(b[w],carry);
    }
}
struct Mon{int i;K a;};
struct Test{
    int d,n,J,W;vector<Mon> ms;Bits ev[14][64]={};
    Test(int d):d(d),n(22+4*d),J(n/4){
        for(int i=0;i<=d;i++)for(K a=0;a<64;a++)if(i+pc(a)<=d)ms.push_back({i,a});
        assert(ms.size()<=320&&J<14);W=(ms.size()+63)/64;
        for(int j=0;j<=J;j++)for(K a=0;a<64;a++)for(unsigned k=0;k<ms.size();k++)
            if((j&ms[k].i)==ms[k].i&&(a&ms[k].a)==ms[k].a)ev[j][a][k/64]|=1ull<<(k%64);
    }
    bool check(const F&f){
        Bits piv[320]={};
        for(int j=1;j<=J;j++){
            U bad=(j<=12)?~f[12-j]:~0ull;
            for(;bad;bad&=bad-1){
                Bits r=ev[j][__builtin_ctzll(bad)];
                for(int w=W-1;w>=0;--w)while(r[w]){
                    int p=64*w+63-__builtin_clzll(r[w]);
                    if(!p)return false;
                    if(!piv[p][w]){piv[p]=r;goto inserted;}
                    for(int i=0;i<=w;i++)r[i]^=piv[p][i];
                }
                inserted:;
            }
        }
        Bits sol={1};
        auto eval=[&](const Bits&r){int z=0;for(int u=0;u<W;u++)z^=__builtin_parityll(sol[u]&r[u]);return z;};
        for(unsigned p=1;p<ms.size();p++)if(eval(piv[p]))sol[p/64]|=1ull<<(p%64);
        assert(eval(ev[0][0])==1);
        for(int j=1;j<=J;j++){
            U bad=(j<=12)?~f[12-j]:~0ull;
            for(;bad;bad&=bad-1)assert(!eval(ev[j][__builtin_ctzll(bad)]));
        }
        return true;
    }
};
vector<Test> tests;
int certify(const F&f,int h){
    if(f[12]&1)return 8;
    for(auto&t:tests)if(t.n<=84-4*h&&t.check(f))return t.d;
    return -1;
}
long long C(int n,int k){
    if(k<0||k>n)return 0;
    long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    for(int d=0;d<=7;d++)tests.emplace_back(d);
    using Perm=array<int,25>;vector<Perm> perms;
    array<int,5> r={0,1,2,3,4};
    do{array<int,5> c={0,1,2,3,4};
        do{for(int t=0;t<2;t++){
            Perm p;for(int k=0;k<25;k++)p[k]=t?5*c[k%5]+r[k/5]:5*r[k/5]+c[k%5];
            perms.push_back(p);
        }}while(next_permutation(c.begin()+1,c.begin()+4));
    }while(next_permutation(r.begin()+1,r.begin()+4));
    assert(perms.size()==72);
    auto start=chrono::steady_clock::now();
    for(int h:{13,12,11,10,9}){
        vector<bool> seen(1u<<25);
        long long old=0,newly=0,left=0,orbits=0,missOrbits=0;
        K first=0;long long hist[9]={};
        for(K H=(1u<<h)-1;H<(1u<<25);){
            if(!seen[H]){
                int w=0;
                for(auto&p:perms){
                    K z=0;for(K t=H;t;t-=bit(t))z|=1u<<p[ix(t)];
                    if(!seen[z]){seen[z]=true;w++;}
                }
                F f=ordinary(H);int d=certify(f,h);
                if(d>=0)old+=w;
                else{
                    split(H,f);d=certify(f,h);
                    if(d>=0){newly+=w;hist[d]+=w;}
                    else{left+=w;missOrbits++;if(!first)first=H;}
                }
                if((++orbits&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d H-orbits=%lld old=%lld newly=%lld open=%lld first_open=%u\n",
                           h,orbits,old,newly,left,first);return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(old+newly+left==C(25,h));
        printf("h=%d H-orbits=%lld old=%lld newly=%lld open=%lld open-orbits=%lld first_open=%u\n",
               h,orbits,old,newly,left,missOrbits,first);
        for(int i=0;i<=8;i++)if(hist[i])printf(" new bin %d (8=direct): %lld labeled H\n",i,hist[i]);
        for(int b:{34,35}){
            long long perH=C(25-h,18-h)*C(18,b-2*h);
            printf(" b=%d certified=%lld outstanding=%lld labeled (support,B)\n",
                   b,perH*(old+newly),perH*left);
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_split_") as td:
    src, exe = Path(td, "split.cpp"), Path(td, "split")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

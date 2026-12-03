```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test both decrement budgets at once. After reserving four half-terms on
# each cell of H={B>=2}, at least N=84-4|H| half-terms remain. Treat these
# residual terms as completely arbitrary: a success needs no enumeration
# of Q, the light cells, or the decrements.
#
# For residual length 4j and sum 4a in C8^6, a completion exists iff a
# is the XOR of w=12-j distinct H cells. Seek a Boolean polynomial f(j,a)
# vanishing on every noncompletable pair with j>0, with f(0,0)=1.
# Use monomials binom(j,i)*prod(a_k), of weight i+#k <= d. On residual
# subsets, multiply by the seven indicators that length and all six sums
# are 0 mod 4. Each indicator is binom(x+3,3) mod 2. On their support,
# binom(j,i)=binom(length,4i) and a_k=binom(sum_k,4) mod 2 (Lucas).
# The resulting Boolean polynomial in the indexed selection bits has
# degree <=21+4d: binom(sum x_i*g_i,t) has degree <=t by expanding
# [z^t] prod_i (1+x_i*((1+z)^g_i-1)). Its sum over the subsets of
# n=22+4d residual terms is even. The empty subset contributes one,
# forcing a nonempty completable subset. An unsuccessful polynomial test
# is only a missed sufficient certificate, NOT an absent even witness.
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
using Bits=array<U,5>;
using Sums=array<U,19>;
int pc(K x){return __builtin_popcount(x);}
int ix(K x){return __builtin_ctz(x);}
K bit(K x){return x&-x;}
const K ALL=(1u<<25)-1;
const int A[5]={0,3,5,6,7};
int label(int k){return A[k/5]*8+A[k%5];}
U translate(U x,int a){
    static const U lo[6]={0x5555555555555555ull,0x3333333333333333ull,
        0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,
        0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(int i=0;i<6;i++)if(a>>i&1){
        int s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);
    }
    return x;
}
Sums sums(K H){
    Sums f={1};int h=0;
    for(;H;H-=bit(H)){
        int a=label(ix(H));++h;
        for(int w=h;w;--w)f[w]|=translate(f[w-1],a);
    }
    return f;
}
struct Mon{int i;K a;};
struct Test{
    int d,n,J,W;
    vector<Mon> mons;
    Bits ev[14][64]={};
    Test(int deg):d(deg),n(22+4*d),J(n/4){
        for(int i=0;i<=d;i++)for(K a=0;a<64;a++)
            if(i+pc(a)<=d)mons.push_back({i,a});
        assert(mons[0].i==0&&mons[0].a==0&&mons.size()<=320&&J<14);
        W=(mons.size()+63)/64;
        for(int j=0;j<=J;j++)for(K a=0;a<64;a++)
            for(unsigned k=0;k<mons.size();k++){
                auto m=mons[k];
                if((j&m.i)==m.i&&(a&m.a)==m.a)ev[j][a][k/64]|=1ull<<(k%64);
            }
    }
    bool check(const Sums&F,Bits&f){
        Bits pivot[320]={};
        auto insert=[&](Bits r){
            for(int w=W-1;w>=0;--w)while(r[w]){
                int p=64*w+63-__builtin_clzll(r[w]);
                if(p==0)return false; // e_0 in span: impossible f(0,0)=1
                if(!pivot[p][w]){pivot[p]=r;return true;}
                for(int u=0;u<=w;u++)r[u]^=pivot[p][u];
            }
            return true;
        };
        // At nonzero length only unattainable W-targets impose equations.
        for(int j=1;j<=J;j++){
            U bad=(j<=12)?~F[12-j]:~0ull;
            for(;bad;bad&=bad-1)
                if(!insert(ev[j][__builtin_ctzll(bad)]))return false;
        }
        f={1};
        auto eval=[&](const Bits&r){
            int p=0;for(int u=0;u<W;u++)p^=__builtin_parityll(f[u]&r[u]);return p;
        };
        for(unsigned p=1;p<mons.size();p++)
            if(eval(pivot[p]))f[p/64]|=1ull<<(p%64);
        assert(eval(ev[0][0])==1);
        for(int j=1;j<=J;j++)for(int a=0;a<64;a++)
            if(j>12||!(F[12-j]>>a&1))assert(!eval(ev[j][a]));
        return true;
    }
};
long long C(int n,int k){
    if(k<0||k>n)return 0;
    long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    vector<Test> tests;for(int d=0;d<=7;d++)tests.emplace_back(d);
    // Only the reserved packets 4g matter here, so all affine binary
    // permutations of the 4-point plane fixing the fifth point are valid.
    // They extend separately on both sides to affine automorphisms mod 8.
    // All unreserved terms are arbitrary; translation preserves length 48.
    vector<array<int,25>> perms;
    array<int,5> r={0,1,2,3,4};
    do{array<int,5> c={0,1,2,3,4};
        do{for(int t=0;t<2;t++){
            array<int,25> p;
            for(int k=0;k<25;k++)p[k]=t?5*c[k%5]+r[k/5]:5*r[k/5]+c[k%5];
            perms.push_back(p);
        }}while(next_permutation(c.begin(),c.begin()+4));
    }while(next_permutation(r.begin(),r.begin()+4));
    assert(perms.size()==1152);
    auto start=chrono::steady_clock::now();
    for(int h=13;h>=8;--h){
        vector<bool> seen(1u<<25);
        long long hist[10][2]={},orbits=0,labeled=0;
        K firstMiss=0;bool example=false;
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;
                for(auto&p:perms){
                    K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}
                }
                Sums F=sums(H);int bin=9;
                if(F[12]&1)bin=8;
                else for(auto&T:tests){
                    if(T.n>84-4*h)break;
                    Bits f;if(!T.check(F,f))continue;
                    bin=T.d;
                    if(!example){
                        printf("Example h=%d H=%u n=%d d=%d f monomials (i,a-mask):",
                               h,H,T.n,T.d);
                        for(unsigned k=0;k<T.mons.size();k++)
                            if(f[k/64]>>(k%64)&1)printf(" (%d,%u)",T.mons[k].i,T.mons[k].a);
                        puts("");example=true;
                    }
                    break;
                }
                if(bin==9&&!firstMiss)firstMiss=H;
                hist[bin][0]++;hist[bin][1]+=w;orbits++;labeled+=w;
                if((orbits&63)==0&&chrono::duration<double>(
                    chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d orbits=%lld labeled=%lld certified=%lld\n",
                           h,orbits,labeled,labeled-hist[9][1]);return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(labeled==C(25,h));
        printf("h=%d complete H census: %lld orbits, %lld labeled; direct=%lld polynomial=%lld unresolved=%lld first unresolved H=%u\n",
               h,orbits,labeled,hist[8][1],labeled-hist[8][1]-hist[9][1],hist[9][1],firstMiss);
        for(int d=0;d<=7;d++)if(hist[d][1])
            printf(" minimum d=%d orbits=%lld labeled=%lld\n",d,hist[d][0],hist[d][1]);
        for(int b:{34,35}){
            long long perH=C(25-h,18-h)*C(18,b-2*h);
            printf(" b=%d labeled (support,B) certified by this test=%lld / %lld\n",
                   b,perH*(labeled-hist[9][1]),perH*labeled);
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_packet_") as td:
    src, exe = Path(td, "test.cpp"), Path(td, "test")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

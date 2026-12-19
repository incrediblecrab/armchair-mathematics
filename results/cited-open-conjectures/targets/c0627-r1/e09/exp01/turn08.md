```python
import shutil, subprocess, tempfile
from pathlib import Path

# K={B>0}=H union Q. Reserve just two half-terms on each cell of K;
# unlike reserving four on H, this exploits the breadth of the support.
# The other >=84-2|K| half-terms may be arbitrary. Test whether a subset
# of the reserved terms can complete a residual subset of length 4j
# and sum 4a. Use the parity-polynomial certificate from turn 5.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;
using Bits=array<U,9>;using F=array<U,13>;
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}
int pc(K x){return __builtin_popcount(x);}
const int A[5]={0,3,5,6,7};
int lab(int k){return 64+8*A[k/5]+A[k%5];}
struct Lin{
    int p[7]={};K mask[7]={};vector<K>dep;
    Lin(K cells){
        for(K t=cells;t;t-=bit(t)){
            K z=bit(t);int a=lab(ix(z));
            while(a){
                int j=31-__builtin_clz(a);
                if(!p[j]){p[j]=a;mask[j]=z;break;}
                a^=p[j];z^=mask[j];
            }
            if(!a)dep.push_back(z);
        }
    }
    bool solve(int a,K&z){
        z=0;while(a){
            int j=31-__builtin_clz(a);if(!p[j])return false;
            a^=p[j];z^=mask[j];
        }
        return true;
    }
};
// Three bits of seven coordinate sums in parallel (bit 6 counts length).
void digits(K z,int&lo,int&mid,int&hi){
    lo=mid=hi=0;
    for(;z;z-=bit(z)){
        int a=lab(ix(z));hi^=mid&lo&a;mid^=lo&a;lo^=a;
    }
}
F paironly(K cells,const Lin&l){
    F f={1};K v=0;
    for(K t=1;t<(1u<<l.dep.size());t++){
        v^=l.dep[ix(t)];int lo,mid,hi;digits(v,lo,mid,hi);assert(!lo);
        f[pc(v)/2]|=1ull<<(mid&63);
    }
    return f;
}
void singles(K cells,const Lin&l,F&f){
    K P=0;
    for(K t=1;t<(1u<<l.dep.size());t++){
        P^=l.dep[ix(t)];int p0,p1,p2;digits(P,p0,p1,p2);assert(!p0);
        // Use one on P, two on V disjoint from P. Low two bits vanish
        // exactly when the syndrome of V equals p1.
        Lin rest(cells^P);K v;if(!rest.solve(p1,v))continue;
        for(K i=0;i<(1u<<rest.dep.size());i++){
            if(i)v^=rest.dep[ix(i)];
            int v0,v1,v2;digits(v,v0,v1,v2);assert(v0==p1);
            int length=pc(P)+2*pc(v);assert(!(length%4));
            f[length/4]|=1ull<<((p2^v1^(p1&v0))&63);
        }
    }
}
struct Test{
    int d,J,W;vector<pair<int,int>> mon;Bits ev[18][64]={};
    Test(int d):d(d),J((22+4*d)/4){
        for(int i=0;i<=d;i++)for(int a=0;a<64;a++)if(i+pc(a)<=d)mon.push_back({i,a});
        W=(mon.size()+63)/64;assert(W<=9&&J<18);
        for(int j=0;j<=J;j++)for(int a=0;a<64;a++)for(unsigned k=0;k<mon.size();k++){
            auto [i,b]=mon[k];if((j&i)==i&&(a&b)==b)ev[j][a][k/64]|=1ull<<(k%64);
        }
    }
    bool check(const F&f){
        // First impose that f is identically zero at lengths where no
        // target is completable. Work in the a-monomial basis there.
        Bits pivot[576]={};
        auto insert=[&](Bits r){
            for(int w=W-1;w>=0;--w)while(r[w]){
                int p=64*w+63-__builtin_clzll(r[w]);if(!p)return false;
                if(!pivot[p][w]){pivot[p]=r;return true;}
                for(int u=0;u<=w;u++)r[u]^=pivot[p][u];
            }
            return true;
        };
        for(int j=1;j<=J;j++)if(j>12||!f[12-j]){
            for(int b=0;b<64;b++){
                Bits r={};
                for(unsigned k=0;k<mon.size();k++)if(mon[k].second==b&&(j&mon[k].first)==mon[k].first)
                    r[k/64]|=1ull<<(k%64);
                if(!insert(r))return false;
            }
        }
        for(int j=1;j<=min(12,J);j++)if(f[12-j]){
            for(U bad=~f[12-j];bad;bad&=bad-1)
                if(!insert(ev[j][__builtin_ctzll(bad)]))return false;
        }
        Bits sol={1};
        auto eval=[&](const Bits&r){int z=0;for(int u=0;u<W;u++)z^=__builtin_parityll(sol[u]&r[u]);return z;};
        for(unsigned p=1;p<mon.size();p++)if(eval(pivot[p]))sol[p/64]|=1ull<<(p%64);
        assert(eval(ev[0][0]));
        for(int j=1;j<=J;j++){
            U bad=j<=12?~f[12-j]:~0ull;
            for(;bad;bad&=bad-1)assert(!eval(ev[j][__builtin_ctzll(bad)]));
        }
        return true;
    }
};
// An inexpensive sufficient polynomial: choose one fixed a-polynomial
// g(a) and a length-only polynomial vanishing at every unsafe length.
struct Cheap{
    int d,J;
    vector<pair<U,int>> g;
    Cheap(int d):d(d),J((22+4*d)/4){
        g.push_back({~0ull,0});
        for(int a=1;a<64;a++){
            U z=0;for(int y=0;y<64;y++)if(!__builtin_parity(a&y))z|=1ull<<y;
            g.push_back({z,1});
        }
    }
    bool check(const F&f){
        for(auto [mask,s]:g){
            int p[16]={};bool ok=true;
            for(int j=1;j<=J&&ok;j++){
                if(j<=12&&!(mask&~f[12-j]))continue;
                int x=0;for(int i=0;i<=d-s;i++)if((j&i)==i)x|=1<<i;
                while(x){int k=31-__builtin_clz(x);if(!k){ok=false;break;}
                    if(!p[k]){p[k]=x;break;}x^=p[k];}
            }
            if(ok)return true;
        }
        return false;
    }
};
long long C(int n,int k){
    if(k<0||k>n)return 0;long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    vector<array<int,25>> perm;array<int,5> a={0,1,2,3,4};
    do{array<int,5>b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        array<int,25>p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
        perm.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    assert(perm.size()==72);
    auto start=chrono::steady_clock::now();
    for(int m=18;m>=12;m--){
        int d=(84-2*m-22)/4;
        Test full(d);Cheap cheap(d);
        vector<bool> seen(1u<<25);long long hist[3]={},orb[3]={};K first=0;
        for(K z=(1u<<m)-1;z<(1u<<25);){
            if(!seen[z]){
                int w=0;for(auto&p:perm){
                    K u=0;for(K t=z;t;t-=bit(t))u|=1u<<p[ix(t)];
                    if(!seen[u]){seen[u]=true;w++;}
                }
                Lin l(z);F f=paironly(z,l);
                int bin=0;
                if(!cheap.check(f)){
                    singles(z,l,f);
                    bin=cheap.check(f)||full.check(f)?1:2;
                }
                hist[bin]+=w;orb[bin]++;if(bin==2&&!first)first=z;
                if(((orb[0]+orb[1]+orb[2])&31)==0&&chrono::duration<double>(
                    chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL m=%d certified=%lld open=%lld first_open=%u visited orbits=%lld\n",
                           m,hist[0]+hist[1],hist[2],first,orb[0]+orb[1]+orb[2]);return 0;
                }
            }
            K a=bit(z),b=z+a;z=b|(((z^b)/a)>>2);
        }
        assert(hist[0]+hist[1]+hist[2]==C(25,m));
        printf("m=%d d=%d K orbits=%lld pair-only-cheap=%lld further-certified=%lld open=%lld open-orbits=%lld first_open=%u\n",
               m,d,orb[0]+orb[1]+orb[2],hist[0],hist[1],hist[2],orb[2],first);
        for(int b:{34,35}){
            long long per=C(25-m,18-m),ways=0;
            for(int k=0;k<=m;k++)ways+=C(m,k)*C(m-k,b-m-2*k);
            printf(" b=%d certified=%lld / %lld labeled (support,B) in positive-support stratum\n",
                   b,per*ways*(hist[0]+hist[1]),per*ways*C(25,m));
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_pos_") as td:
    src, exe = Path(td, "pos.cpp"), Path(td, "pos")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

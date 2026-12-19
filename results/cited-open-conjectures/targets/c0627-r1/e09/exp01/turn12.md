```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

# The residual after reserving 4H is not arbitrary: it has exactly
# N=84-4h terms, with at most THREE per cell. This removes constraints
# at BOTH ends of the parity-polynomial test.
#
# Low end: length four with sum divisible by four requires four copies
# of the same Boolean cell, which is impossible. Compute exact universal
# target masks for lengths 4,8,12,16 under the cap three.
#
# High end: at least four row labels or four column labels each occur
# at least twice. Otherwise the intersection of the <=3 frequent rows
# and <=3 frequent columns contributes <=27, and the infrequent labels
# contribute at most 10 more, below N>=40. For any such four labels and
# ANY total modulo 4 on that axis, we can delete two terms so that the
# remaining total is not the sum of two labels mod 4 (verified below).
# Take those remaining n=N-2 terms as the polynomial variables. Their
# length n-2 layer CANNOT have sum divisible by 4: its complement is
# exactly two terms. Thus j=floor(n/4) is excluded, not just downweighted.
A = (0, 3, 5, 6, 7)
def vec(a):
    return tuple((a >> i) & 1 for i in range(3))
def add(x, y):
    return tuple((a+b) % 4 for a, b in zip(x, y))
def sub(x, y):
    return tuple((a-b) % 4 for a, b in zip(x, y))
def pairs(L):
    return {add(vec(a), vec(b)) for a,b in itertools.combinations_with_replacement(L, 2)}
allpairs = pairs(A)
minimum = min(sum(sub(t,p) not in allpairs for p in pairs(L))
              for L in itertools.combinations(A,4)
              for t in itertools.product(range(4),repeat=3))
assert minimum > 0
print("Four frequent labels: minimum number of pair sums eliminating the top layer =",
      minimum, flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using F=array<U,14>;using Bits=array<U,5>;
const K ALL=(1u<<25)-1;const int A[5]={0,3,5,6,7};
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
int lab(int k){return 64+8*A[k/5]+A[k%5];}
long long C(int n,int k){if(k<0||k>n)return 0;long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}return x;
}
U possible[14];
using V=array<int,5>;
void lowmasks(){
    fill(possible,possible+14,~0ull);
    for(int j=1;j<=4;j++){
        vector<V> m[8]; V r={};
        auto gen=[&](auto&&self,int i,int left)->void{
            if(i==5){
                if(left)return;
                int a=0;
                for(int l=0;l<3;l++){int s=0;for(int k=0;k<5;k++)if(A[k]>>l&1)s+=r[k];
                    if(s%4)return;a|=((s/4)&1)<<l;}
                m[a].push_back(r);return;
            }
            for(int t=0;t<=min(15,left);t++){r[i]=t;self(self,i+1,left-t);}
        };
        gen(gen,0,4*j);U f=0;
        for(int x=0;x<8;x++)for(int y=0;y<8;y++){
            bool ok=false;
            for(V r:m[x]){
                sort(r.rbegin(),r.rend());
                for(const V&c:m[y]){
                    int lhs=0,i=0;
                    for(;i<5;i++){
                        lhs+=r[i];int rhs=0;for(int z:c)rhs+=min(3*(i+1),z);
                        if(lhs>rhs)break;
                    }
                    if(i==5){ok=true;break;}
                }
                if(ok)break;
            }
            if(ok)f|=1ull<<(8*x+y);
        }
        possible[j]=f;
        printf("Residual length %d: possible divided target mask %016llx, %d/64 targets\n",
               4*j,f,__builtin_popcountll(f));
    }
    assert(!possible[1]);
}
struct Test{
    int d,J,N,W;Bits ev[14][64]={};
    Test(int d):d(d),J((22+4*d)/4){
        N=0;for(int i=0;i<=d;i++)for(int s=0;s<64;s++)if(i+pc(s)<=d){
            for(int j=0;j<=J;j++)if((j&i)==i)for(int a=0;a<64;a++)if((a&s)==s)
                ev[j][a][N/64]|=1ull<<(N%64);++N;
        }
        W=(N+63)/64;assert(W<=5&&J<14);
    }
    bool check(const F&f){
        if(f[12]&1)return true;
        Bits pivot[320]={};
        for(int j=1;j<J;j++){
            U bad=possible[j]&~f[12-j];
            for(;bad;bad&=bad-1){
                Bits r=ev[j][__builtin_ctzll(bad)];
                for(int w=W-1;w>=0;--w)while(r[w]){
                    int k=64*w+63-__builtin_clzll(r[w]);if(!k)return false;
                    if(!pivot[k][w]){pivot[k]=r;goto inserted;}
                    for(int i=0;i<=w;i++)r[i]^=pivot[k][i];
                }
                inserted:;
            }
        }
        Bits sol={1};
        auto eval=[&](const Bits&r){int t=0;for(int w=0;w<W;w++)t^=__builtin_parityll(r[w]&sol[w]);return t;};
        for(int k=1;k<N;k++)if(eval(pivot[k]))sol[k/64]|=1ull<<(k%64);
        assert(eval(ev[0][0]));
        for(int j=1;j<J;j++)for(U z=possible[j]&~f[12-j];z;z&=z-1)
            assert(!eval(ev[j][__builtin_ctzll(z)]));
        return true;
    }
};
F packets(K H){
    F f={1};int h=0;
    for(;H;H-=bit(H)){int a=lab(ix(H))&63;++h;for(int j=h;j;j--)f[j]|=shift(f[j-1],a);}
    return f;
}
struct Lin{
    int p[7]={};K repr[7]={};vector<K>dep;
    Lin(K cells){for(;cells;cells-=bit(cells)){
        K v=bit(cells);int a=lab(ix(v));
        while(a){int j=31-__builtin_clz(a);if(!p[j]){p[j]=a;repr[j]=v;break;}
            a^=p[j];v^=repr[j];}
        if(!a)dep.push_back(v);
    }}
    bool solve(int a,K&v){v=0;while(a){int j=31-__builtin_clz(a);if(!p[j])return false;
        a^=p[j];v^=repr[j];}return true;}
};
void digits(K v,int&lo,int&mid,int&hi){
    lo=mid=hi=0;for(;v;v-=bit(v)){int a=lab(ix(v));hi^=lo&mid&a;mid^=lo&a;lo^=a;}
}
int certify(K H,Test&T){
    F f=packets(H);if(T.check(f))return 0;
    Lin l(H);int count=1<<l.dep.size();
    for(int stage=0;stage<2;stage++){
        K P=0;
        for(int i=0;i<(stage?count:1);i++){
            if(i)P^=l.dep[ix(i)];
            if(stage&&!P)continue;
            int p0,p1,p2;digits(P,p0,p1,p2);assert(!p0);
            K v;if(!l.solve(p1,v))continue;
            for(int j=0;j<count;j++){
                if(j)v^=l.dep[ix(j)];
                int v0,v1,v2;digits(v,v0,v1,v2);assert(v0==p1);
                int n=pc(P)+2*pc(v);assert(!(n%4));
                int a=(p2^v1^(p1&v0))&63;K rem=H&~(P|v);F g=packets(rem);
                for(int w=0;w<=pc(rem);w++)f[n/4+w]|=shift(g[w],a);
            }
        }
        if(T.check(f))return stage+1;
    }
    return 3;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);lowmasks();
    vector<array<int,25>> perm;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        array<int,25>p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
        perm.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    assert(perm.size()==72);
    auto start=chrono::steady_clock::now();
    for(int h:{11,10,9}){
        Test T(15-h);
        vector<bool> seen(1u<<25);long long hist[4]={},orb[4]={};K first=0;
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perm){K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}}
                int b=certify(H,T);hist[b]+=w;orb[b]++;if(b==3&&!first)first=H;
                if(((orb[0]+orb[1]+orb[2]+orb[3])&127)==0&&chrono::duration<double>(
                    chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d certified=%lld open=%lld first_open=%u\n",
                           h,hist[0]+hist[1]+hist[2],hist[3],first);return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(hist[0]+hist[1]+hist[2]+hist[3]==C(25,h));
        printf("h=%d: four-packets=%lld further even packets=%lld further full reserve=%lld open=%lld open orbits=%lld first_open=%u\n",
               h,hist[0],hist[1],hist[2],hist[3],orb[3],first);
        for(int b:{34,35}){
            long long per=C(25-h,18-h)*C(18,b-2*h);
            printf(" b=%d certified=%lld / %lld labeled (support,B)\n",b,per*(C(25,h)-hist[3]),per*C(25,h));
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_ends_") as td:
    src, exe = Path(td,"ends.cpp"), Path(td,"ends")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

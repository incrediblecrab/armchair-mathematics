```python
import shutil, subprocess, tempfile
from pathlib import Path

# At h=9,10,11 the parity certificate of degree d=15-h needs only
# 82-4h residual terms, not 84-4h. Spend the spare two on actual cells.
# Test all one- and two-term extensions of the 4H reserve as needed.
# A failure must have Q union (S\D) contained in a clique of bad pairs.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using F=array<U,14>;using Bits=array<U,5>;
const K ALL=(1u<<25)-1;
const int A[5]={0,3,5,6,7};
int lab(int k){return 64+8*A[k/5]+A[k%5];}
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}return x;
}
F ordinary(K H){
    F f={1};int h=0;
    for(;H;H-=bit(H)){int a=lab(ix(H))&63;++h;for(int j=h;j;j--)f[j]|=shift(f[j-1],a);}
    return f;
}
struct Test{
    int d,J,N,W;Bits ev[14][64]={};
    Test(int d):d(d),J((22+4*d)/4){
        N=0;for(int i=0;i<=d;i++)for(int s=0;s<64;s++)if(i+pc(s)<=d){
            for(int j=0;j<=J;j++)if((j&i)==i)for(int a=0;a<64;a++)if((a&s)==s)
                ev[j][a][N/64]|=1ull<<(N%64);
            N++;
        }W=(N+63)/64;assert(W<=5&&J<14);
    }
    bool check(const F&f){
        if(f[12]&1)return true;
        Bits pivot[320]={};
        for(int j=1;j<=J;j++){
            U bad=(j<=12)?~f[12-j]:~0ull;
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
        for(int j=1;j<=J;j++){
            U z=j<=12?~f[12-j]:~0ull;for(;z;z&=z-1)assert(!eval(ev[j][__builtin_ctzll(z)]));
        }
        return true;
    }
};
// Local subset masks make all completions with fixed extra terms cheap.
// On H write the counts 1_P+2*1_V+4*1_W. P and V may overlap;
// W is disjoint from both. The fixed extras are counted separately.
struct Local{
    struct Data{int lo=0,mid=0,hi=0,n=0;F sums={};};
    vector<Data> v;vector<int> by[128];int all;
    Local(K H):v(1u<<pc(H)),all(int(v.size())-1){
        int labels[12],n=0;for(K t=H;t;t-=bit(t))labels[n++]=lab(ix(t));
        v[0].sums[0]=1;by[0].push_back(0);
        for(int s=1;s<=all;s++){
            auto&p=v[s&(s-1)];auto&x=v[s];int a=labels[ix(s)];
            x.lo=p.lo^a;x.mid=p.mid^(p.lo&a);x.hi=p.hi^(p.mid&p.lo&a);x.n=p.n+1;
            x.sums[0]=1;for(int j=1;j<=x.n;j++)x.sums[j]=p.sums[j]|shift(p.sums[j-1],a&63);
            by[x.lo].push_back(s);
        }
    }
    F exact(int n,int lo,int mid){
        F out={};
        for(int P:by[lo]){
            auto&p=v[P];int m=p.mid^mid^lo;
            int hi=p.hi^((p.mid&mid)|((p.mid^mid)&lo));
            for(int V:by[m]){
                auto&z=v[V];auto&rem=v[all^(P|V)];
                int l=n+p.n+2*z.n;assert(l%4==0);
                int a=(hi^z.mid^m)&63;
                for(int w=0;w<=rem.n;w++)out[l/4+w]|=shift(rem.sums[w],a);
            }
        }
        return out;
    }
};
F unite(F f,const F&g){for(int i=0;i<14;i++)f[i]|=g[i];return f;}
long long offsetTests,pairTests;
struct Search{
    K H;int h;Test&T;Local L;
    F base,one[25];K allowed=ALL,canDouble=ALL;
    int edge[25][25]={};
    unordered_map<int,F> offsets;
    K firstClique=0;
    Search(K H,Test&t):H(H),h(pc(H)),T(t),L(H){base=L.exact(0,0,0);}
    void singles(){
        for(int k=0;k<25;k++){
            int a=lab(k);one[k]=unite(base,L.exact(1,a,0));offsetTests++;
            if(T.check(one[k])){allowed^=1u<<k;canDouble^=1u<<k;}
        }
    }
    void doubles(){
        for(K s=allowed;s;s-=bit(s)){
            int k=ix(s);F f=unite(one[k],L.exact(2,0,lab(k)));offsetTests++;
            if(T.check(f))canDouble^=bit(s);
        }
    }
    bool possible(K e,int budget,int q){
        if(pc(e)<18-budget||pc(H&~e)>budget)return false;
        K u=e&canDouble;
        return pc(H&u)+min(18-h,pc(u&~H))>=q;
    }
    bool good(int i,int j){
        int&v=edge[i][j];if(v)return v==1;
        int a=lab(i),b=lab(j),lo=a^b,mid=a&b,key=128*lo+mid;
        auto it=offsets.find(key);
        if(it==offsets.end())it=offsets.emplace(key,L.exact(2,lo,mid)).first;
        F f=unite(unite(one[i],one[j]),it->second);pairTests++;
        v=T.check(f)?1:-1;return v==1;
    }
    unordered_map<K,bool> memo;
    bool clique(K e,int budget,int q){
        if(!possible(e,budget,q))return false;
        auto it=memo.find(e);if(it!=memo.end())return it->second;
        for(K s=e;s;s-=bit(s)){
            int i=ix(s);
            for(K t=s-bit(s);t;t-=bit(t))if(good(i,ix(t))){
                bool z=clique(e^bit(s),budget,q)||clique(e^bit(t),budget,q);
                memo.emplace(e,z);return z;
            }
        }
        firstClique=e;return true;
    }
};
long long C(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    using Perm=array<int,25>;vector<Perm> perms;array<int,5> r={0,1,2,3,4};
    do{array<int,5> c={0,1,2,3,4};do{for(int t=0;t<2;t++){
        Perm p;for(int k=0;k<25;k++)p[k]=t?5*c[k%5]+r[k/5]:5*r[k/5]+c[k%5];perms.push_back(p);
    }}while(next_permutation(c.begin()+1,c.begin()+4));}while(next_permutation(r.begin()+1,r.begin()+4));
    assert(perms.size()==72);
    auto start=chrono::steady_clock::now();
    for(int h:{11,10,9}){
        Test T(15-h);
        vector<bool> seen(1u<<25);long long orbit=0,weight=0,hist[2][4]={},op[2]={};
        K first[2]={},cl[2]={};offsetTests=pairTests=0;
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perms){K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}}
                int bin[2]={};
                if(!T.check(ordinary(H))){
                    Search S(H,T);
                    if(!T.check(S.base)){
                        S.singles();
                        if(S.possible(S.allowed,2,34-2*h)||S.possible(S.allowed,4,35-2*h))S.doubles();
                        for(int j=0;j<2;j++){
                            int d=2+2*j,q=34+j-2*h;
                            if(!S.possible(S.allowed,d,q))bin[j]=1;
                            else{
                                S.memo.clear();
                                if(!S.clique(S.allowed,d,q))bin[j]=2;
                                else{bin[j]=3;op[j]++;if(!first[j]){first[j]=H;cl[j]=S.firstClique;}}
                            }
                        }
                    }
                }
                for(int j=0;j<2;j++)hist[j][bin[j]]+=w;
                orbit++;weight+=w;
                if((orbit&63)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d H-orbits=%lld labeled H=%lld\n",h,orbit,weight);
                    for(int j=0;j<2;j++)printf(" b=%d certified H=%lld open H=%lld first_open=%u clique=%u\n",
                        34+j,weight-hist[j][3],hist[j][3],first[j],cl[j]);
                    return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(weight==C(25,h));
        printf("h=%d H-orbits=%lld labeled H=%lld one-cell tests=%lld distinct-pair tests=%lld\n",
            h,orbit,weight,offsetTests,pairTests);
        for(int j=0;j<2;j++){
            long long per=C(25-h,18-h)*C(18,34+j-2*h);
            printf(" b=%d baseline=%lld one-cell closure=%lld distinct-pair closure=%lld open H=%lld open-orbits=%lld first_open=%u clique=%u\n",
                34+j,hist[j][0],hist[j][1],hist[j][2],hist[j][3],op[j],first[j],cl[j]);
            printf(" labeled (support,B) certified at least %lld / %lld\n",per*(weight-hist[j][3]),per*weight);
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_spare_") as td:
    src, exe = Path(td, "spare.cpp"), Path(td, "spare")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

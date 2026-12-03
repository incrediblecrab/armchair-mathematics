```python
# Noncyclic s=2 matrices for the two largest gaps in the cyclic scan.
# Start with a cyclic (b+3)-code and cut it by one noncyclic parity check.
# Bit j of h is the parity check on coordinate j of the length-31 word.
import shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using W=uint32_t;
using L=uint64_t;
constexpr W U=0x7fffffffU;
constexpr int batches=4;
int deg(W x){return 31-__builtin_clz(x);}
W rot(W x){return ((x<<1)&U)|(x>>30);}
W mul(W a,W b){W c=0;while(b){if(b&1)c^=a;a<<=1;b>>=1;}return c;}
W remp(W x,W g){while(x && deg(x)>=deg(g))x^=g<<(deg(x)-deg(g));return x;}
L sm(L &v){
    L z=(v+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
W H[batches][64]; L tab[batches][4][256];
vector<W> gen[32];
void init(){
    vector<W> fac={3};
    for(W i=33;i<64;i+=2)if(!remp(U+2,i))fac.push_back(i);
    assert(fac.size()==7);
    for(int m=0;m<128;m++){
        W g=1;
        for(int i=0;i<7;i++)if((m>>i)&1)g=mul(g,fac[i]);
        gen[31-deg(g)].push_back(g);
    }
    for(auto &v:gen)sort(v.begin(),v.end());
    L seed=31;
    for(int a=0;a<batches;a++){
        for(auto &h:H[a])h=W(sm(seed))&U;
        for(int j=0;j<4;j++)for(int x=1;x<256;x++){
            int p=__builtin_ctz(x)+8*j;
            L col=0;
            for(int i=0;i<64;i++)col|=L((H[a][i]>>p)&1)<<i;
            tab[a][j][x]=tab[a][j][x&(x-1)]^col;
        }
    }
}
L pack(int a,W x){
    auto T=tab[a];
    return T[0][x&255]^T[1][(x>>8)&255]^T[2][(x>>16)&255]^T[3][x>>24];
}
bool kernel(W B,int k,W g,W *K){
    W piv[31]={};
    int d=0;
    for(int i=0;i<k;i++){
        W x=g<<i,y;
        while((y=x&B)){
            int p=deg(y);
            if(!piv[p]){piv[p]=x;break;}
            x^=piv[p];
        }
        if(!y){if(d==3)return false;K[d++]=x;}
    }
    assert(d==3);return true;
}
struct Set {
    W a[512]={};
    static unsigned hash(W x){return (x*0x9e3779b9U)>>23;}
    bool add(W x){
        unsigned i=hash(x);
        while(a[i] && a[i]!=x)i=(i+1)&511;
        if(a[i])return false;
        a[i]=x;return true;
    }
    bool has(W x) const {
        unsigned i=hash(x);
        while(a[i] && a[i]!=x)i=(i+1)&511;
        return a[i]!=0;
    }
};
using M=__uint128_t;
M bit(int i){return M(1)<<i;}
int low(M x){L a=L(x);return a?__builtin_ctzll(a):64+__builtin_ctzll(L(x>>64));}
int check(W A[31][3],W h){
    Set D;
    W V[93];int n=0;
    for(int t=0;t<31;t++){
        W p=0,base[2];int d=0;
        for(W v:{A[t][0],A[t][1],A[t][2]}){
            if(__builtin_parity(v&h)){
                if(!p){p=v;continue;}
                v^=p;
            }
            assert(d<2);base[d++]=v;
        }
        assert(p && d==2);
        for(W x:{base[0],base[1],base[0]^base[1]})
            if(D.add(x))V[n++]=x;
    }
    M F[93]={};
    for(int i=n-1;i>=0;i--){
        M f=0;
        for(int j=i+1;j<n;j++)if(D.has(V[i]^V[j]))f|=bit(j);
        F[i]=f;
        for(M y=f;y;y&=y-1){
            M common=f&F[low(y)];
            for(M z=common;z;z&=z-1)if(common&F[low(z)])return 0;
        }
    }
    return n;
}
struct Stats{
    int total=0,ok=0,maxg=0,maxh=0,miss=0,exD=0;
    W exB=0,exG=0,exH=0;
    vector<W> misses;
} S[32];
int search(W B,int b){
    auto &s=S[b];++s.total;
    int gi=0;
    for(W g:gen[b+3]){
        ++gi;
        W K[3],A[31][3];
        if(!kernel(B,b+3,g,K))continue;
        for(int t=0;t<31;t++)for(int j=0;j<3;j++){
            A[t][j]=K[j];K[j]=rot(K[j]);
        }
        for(int a=0;a<batches;a++){
            L good=~L(0);
            for(int t=0;t<31 && good;t++)
                good&=pack(a,A[t][0])|pack(a,A[t][1])|pack(a,A[t][2]);
            for(;good;good&=good-1){
                int j=__builtin_ctzll(good);
                W h=H[a][j];int n=check(A,h);
                if(!n)continue;
                ++s.ok;s.maxg=max(s.maxg,gi);s.maxh=max(s.maxh,64*a+j+1);
                if(!s.exG || B<s.exB){s.exB=B;s.exG=g;s.exH=h;s.exD=n;}
                return 1;
            }
        }
    }
    if(++s.miss<=60)s.misses.push_back(B);
    return 0;
}
int e[30],a[31],w,b;
void neck(int t,int p,int ones,int sum,W m){
    if(ones>w || ones+31-t<w)return;
    if(t==31){
        if(30%p==0 && sum%31==0)search(m|W(b-w),b);
        return;
    }
    int z=a[t-p];
    a[t]=z;neck(t+1,p,ones+z,sum+z*e[t-1],m|(W(z)<<e[t-1]));
    if(!z){a[t]=1;neck(t+1,t,ones+1,sum+e[t-1],m|(1U<<e[t-1]));}
}
int main(){
    init();int x=1;for(int &v:e){v=x;x=x*3%31;}
    for(int target:{12,17}){
        b=target;
        for(w=b-1;w<=b;w++)neck(1,1,0,0,0);
        auto &s=S[b];
        printf("b=%d tested=%d certified=%d missed=%d max_generator_index=%d max_h_index=%d"
               " example(Bmask,g,h,|D|)=(%u,%u,%u,%d)\n",
               b,s.total,s.ok,s.miss,s.maxg,s.maxh,s.exB,s.exG,s.exH,s.exD);
        printf("First misses:");for(W m:s.misses)printf(" %u",m);puts("");fflush(stdout);
        assert(s.total==(b==12?151924:285357));
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "cut31")
    cc = next(p for s in ("g++", "clang++", "c++") if (p := shutil.which(s)))
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=285)
```

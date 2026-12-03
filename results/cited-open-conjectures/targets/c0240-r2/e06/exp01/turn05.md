```python
# Close the remaining cyclic misses at b=11,16,21. Assign columns in residue
# order, keeping assigned columns independent in every partially filled window.
# Each (Bmask,s,trial) independently and deterministically specifies a matrix.
import shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <unordered_set>
using namespace std;
using W=uint32_t;
using L=uint64_t;
using M=__uint128_t;
constexpr W U=0x7fffffffU;
int deg(W x){return 31-__builtin_clz(x);}
W mul(W a,W b){W c=0;while(b){if(b&1)c^=a;a<<=1;b>>=1;}return c;}
W remp(W x,W g){while(x && deg(x)>=deg(g))x^=g<<(deg(x)-deg(g));return x;}
L sm(L &v){
    L z=(v+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
vector<W> gen[32];
void init(){
    vector<W> fac={3};
    for(W i=33;i<64;i+=2)if(!remp(U+2,i))fac.push_back(i);
    assert(fac.size()==7);
    for(int m=0;m<128;m++){
        W g=1;
        for(int i=0;i<7;i++)if(m>>i&1)g=mul(g,fac[i]);
        gen[31-deg(g)].push_back(g);
    }
}
bool cyclic_basis(W B,int b){
    for(W g:gen[b]){
        W p[31]={};
        int r=0;
        for(int i=0;i<b;i++){
            W x=(g<<i)&B;
            while(x && p[deg(x)])x^=p[deg(x)];
            if(!x)break;
            p[deg(x)]=x;++r;
        }
        if(r==b)return true;
    }
    return false;
}
struct Basis{
    W p[24]={};
    W reduce(W x)const{while(x && p[deg(x)])x^=p[deg(x)];return x;}
    void insert(W x){x=reduce(x);if(x)p[deg(x)]=x;}
};
int low(M x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
int verify(W B,int b,int s,const array<W,31> &cols){
    int k=b+s;
    Basis all;
    for(W v:cols)all.insert(v);
    if(count(all.p,all.p+k,0U))return -2;
    unordered_set<W> D;
    W w=B;
    for(int t=0;t<31;t++,w=((w<<1)&U)|(w>>30)){
        Basis A;
        for(W z=w;z;z&=z-1)A.insert(cols[__builtin_ctz(z)]);
        assert(count(A.p,A.p+k,0U)==s);
        vector<W> ker={0};
        for(int i=0;i<k;i++)if(!A.p[i]){
            W u=1U<<i;
            for(int j=0;j<k;j++)
                if(__builtin_parity(A.p[j]&u))u^=1U<<j;
            for(W z=w;z;z&=z-1)assert(!__builtin_parity(cols[__builtin_ctz(z)]&u));
            int n=ker.size();
            for(int j=0;j<n;j++)ker.push_back(u^ker[j]);
        }
        assert(ker.size()==(1U<<s));
        for(W u:ker)if(u)D.insert(u);
    }
    vector<W> V(D.begin(),D.end());
    int n=V.size();assert(n<=31*((1<<s)-1));
    M F[93]={};
    for(int i=n-1;i>=0;i--){
        for(int j=i+1;j<n;j++)if(D.count(V[i]^V[j])){
            if(s==1)return -3;
            F[i]|=M(1)<<j;
        }
        if(s==2)for(M y=F[i];y;y&=y-1){
            M C=F[i]&F[low(y)];
            for(M z=C;z;z&=z-1)if(C&F[low(z)])return -3;
        }
    }
    return n;
}
int trial(W B,int b,int s,int attempt,array<W,31>&cols){
    int k=b+s;
    L seed=(L(B)<<32)|(L(s)<<28)|L(attempt);
    Basis spans[31];
    for(int j=0;j<31;j++){
        vector<int> T;
        for(int t=0;t<31;t++)if(B>>((j+31-t)%31)&1)T.push_back(t);
        assert(int(T.size())==b);
        bool assigned=false;
        for(int p=0;p<512;p++){
            W v=W(sm(seed))&((1U<<k)-1);
            if(any_of(T.begin(),T.end(),[&](int t){return !spans[t].reduce(v);}))continue;
            cols[j]=v;
            for(int t:T)spans[t].insert(v);
            assigned=true;break;
        }
        if(!assigned)return -1;
    }
    return verify(B,b,s,cols);
}
vector<W> misses[32];
int e[30],a[31],w,b;
void neck(int t,int p,int ones,int sum,W m){
    if(ones>w || ones+31-t<w)return;
    if(t==31){
        if(30%p==0 && sum%31==0){
            W B=m|W(b-w);
            if(!cyclic_basis(B,b))misses[b].push_back(B);
        }
        return;
    }
    int z=a[t-p];
    a[t]=z;neck(t+1,p,ones+z,sum+z*e[t-1],m|(W(z)<<e[t-1]));
    if(!z){a[t]=1;neck(t+1,t,ones+1,sum+e[t-1],m|(1U<<e[t-1]));}
}
int main(){
    init();int x=1;for(int &v:e){v=x;x=x*3%31;}
    for(int target:{11,16,21}){
        b=target;
        assert(gen[b+1].empty() && gen[b+2].empty());
        for(w=b-1;w<=b;w++)neck(1,1,0,0,0);
        auto &cases=misses[b];
        sort(cases.begin(),cases.end());
        assert(cases.size()==(b==11?26U:b==16?125U:29U));
        int wins[3]={},reject[4]={},maxtrial[3]={},lo=94,hi=0;
        vector<W> failed;
        L hash=14695981039346656037ULL;
        for(W B:cases){
            bool done=false;
            for(int s=1;s<=2 && !done;s++)for(int i=0;i<96;i++){
                array<W,31> cols;
                int d=trial(B,b,s,i,cols);
                if(d<0){++reject[-d];continue;}
                ++wins[s];maxtrial[s]=max(maxtrial[s],i);lo=min(lo,d);hi=max(hi,d);
                for(W z:{B,W(s),W(i),W(d)})hash=(hash^z)*1099511628211ULL;
                for(W v:cols)hash=(hash^v)*1099511628211ULL;
                if(wins[s]==1){
                    printf("Example Bmask=%u s=%d trial=%d |D|=%d columns:",B,s,i,d);
                    for(W v:cols)printf(" %u",v);
                    puts("");
                }
                done=true;break;
            }
            if(!done)failed.push_back(B);
        }
        printf("b=%d tested=%zu s1=%d s2=%d missed=%zu max_trial_0based=%d,%d "
               "|D|_range=%d..%d rejected(greedy,global_rank,clique)=%d,%d,%d "
               "certificate_checksum=%016llx\n",b,cases.size(),wins[1],wins[2],
               failed.size(),maxtrial[1],maxtrial[2],lo,hi,reject[1],reject[2],reject[3],
               (unsigned long long)hash);
        if(!failed.empty()){
            printf("Missing B masks:");for(W m:failed)printf(" %u",m);puts("");
        }
        fflush(stdout);
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "remaining31")
    cc = next(p for s in ("g++", "clang++", "c++") if (p := shutil.which(s)))
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=282)
```

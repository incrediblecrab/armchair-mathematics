```python
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

# Count every surviving (budget, fiber-profile tuple), not just the first
# witness per budget. Permute sections only when their budgets are equal.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <numeric>
#include <vector>
using namespace std;
struct P { int n,f; array<int,6> u; };
struct V { __m128i x; };
int k,r,E,D[12],capn[12],mx[12],idx[12],beginN[12][38],K[37][37];
vector<P> parts,opt[12];
vector<V> pairL[12][12];
unsigned long long countD;
const __m128i zero=_mm_setzero_si128();

int mass(__m128i x) {
    auto z=_mm_sad_epu8(x,zero);
    return _mm_cvtsi128_si32(_mm_add_epi64(z,_mm_srli_si128(z,8)));
}
void gen(int n,int left,int hi,int f,array<int,6>& u) {
    if(!left){parts.push_back({n,f,u});return;}
    if(f==k)return;
    for(int a=min(hi,left);a*(k-f)>=left;--a){
        u[f]=a;gen(n,left-a,a,f+1,u);u[f]=0;
    }
}
void dfs(int i,int left,int w,__m128i L) {
    int future=0;
    for(int j=i+1;j<r;++j)future+=min(mx[j],36+k-w-D[j]);
    int lo=max(1,left-future), hi=min({mx[i],left-(r-1-i),36+k-w-D[i]});
    if(lo>hi)return;
    int first=beginN[i][hi];
    if(i && D[i]==D[i-1])first=max(first,idx[i-1]);
    int end=beginN[i][lo-1];
    for(int a=first;a<end;++a){
        int n=opt[i][a].n, rem=left-n,nw=max(w,n+D[i]);
        int room=0;
        for(int j=i+1;j<r;++j)
            room+=min({mx[j],36+k-nw-D[j],D[j]==D[i]?n:36});
        if(room<rem)continue;
        __m128i T=L;
        for(int j=0;j<i;++j)
            T=_mm_max_epu8(T,pairL[i][j][size_t(idx[j])*opt[i].size()+a].x);
        if(mass(T)>E)continue;
        if(i+1==r){++countD;continue;}
        idx[i]=a;dfs(i+1,rem,nw,T);
    }
}
void run(int slack) {
    E=slack;
    int capsum=0;
    for(int i=0;i<r;++i){
        int f=min(k,D[i]-k+1);
        capn[i]=min(36-k-D[i],E+(r-2)*f);
        if(D[i]==k)capn[i]=min(capn[i],gcd(k-1,36));
        capsum+=capn[i];
    }
    if(capsum<37-k)return;
    int total=0;
    for(int i=0;i<r;++i){
        opt[i].clear();
        for(const auto &u:parts){
            if(u.n>capn[i] || u.n<37-k-(capsum-capn[i]) || u.f>D[i]-k+1)continue;
            int s=0;
            for(int j=0;j<u.f;++j)s+=max(0,u.u[j]-r+2);
            if(s<=E)opt[i].push_back(u);
        }
        if(opt[i].empty())return;
        total+=(mx[i]=opt[i][0].n);
        for(int n=0,a=opt[i].size();n<=37;++n){
            while(a && opt[i][a-1].n<=n)--a;
            beginN[i][n]=a;
        }
    }
    if(total<37-k)return;
    for(int i=1;i<r;++i)for(int j=0;j<i;++j){
        auto &M=pairL[i][j];
        M.clear();M.reserve(opt[i].size()*opt[j].size());
        int internal[11]={};
        for(int h=1;h<2*k;++h)
            for(int l=0;l<r;++l)internal[h-1]+=(l!=i && l!=j && D[l]>=h);
        for(const auto &v:opt[j])for(const auto &u:opt[i]){
            alignas(16) unsigned char b[16]={};
            for(int s=0;s<u.f;++s)for(int t=0;t<v.f;++t){
                int h=s+t;
                b[h]=max(int(b[h]),K[u.u[s]][v.u[t]]-internal[h]);
            }
            for(int h=2*k-3;h>=0;--h)b[h]=max(b[h],b[h+1]);
            M.push_back({_mm_load_si128((__m128i*)b)});
        }
    }
    countD=0;dfs(0,37-k,0,zero);
    if(countD){
        printf("%llu",countD);
        for(int i=0;i<r;++i)printf(" %d",D[i]);
        puts("");
    }
}
void budgets(int i,int lo,int room) {
    if(i==r){run(room);return;}
    for(int d=lo;d*(r-i)<=room;++d){D[i]=d;budgets(i+1,d,room-d);}
}
int main(int argc,char **argv){
    k=atoi(argv[1]);r=atoi(argv[2]);
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b){
        K[a][b]=36;
        for(int q=1;q<=36;++q)if(36%q==0)
            K[a][b]=min(K[a][b],q*((a+q-1)/q+(b+q-1)/q-1));
    }
    array<int,6> u{};
    for(int n=37-k;n;--n)gen(n,n,n,0,u);
    budgets(0,k,36);
}
"""
expected = {6:[9,3,0],5:[81,117,29,1],4:[159,362,213,65,11,0],
            3:[330,786,823,485,249,96,29,6,0]}
with TemporaryDirectory() as td:
    exe = str(Path(td)/"count")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   text=True,input=src,check=True)
    t0=monotonic()
    for k in (6,5,4,3):
        totals=Counter()
        for r,num in enumerate(expected[k],4):
            remaining=min(50,260-(monotonic()-t0))
            if remaining<1:
                print("deferred",k,r,flush=True)
                continue
            try:
                lines=subprocess.check_output([exe,str(k),str(r)],text=True,
                                              timeout=remaining).splitlines()
            except subprocess.TimeoutExpired:
                print("deferred",k,r,"after timeout",flush=True)
                continue
            rows=[tuple(map(int,line.split())) for line in lines]
            assert len(rows)==num,(k,r,len(rows),num)
            n=sum(t[0] for t in rows)
            totals["r"]+=1;totals["budgets"]+=num;totals["profiles"]+=n
            top=max(rows,default=(0,))
            print("k",k,"r",r,"budgets",num,"profile tuples",n,
                  "largest budget count",top,flush=True)
        print("k",k,"complete" if totals["r"]==len(expected[k]) else "partial",
              dict(totals),flush=True)
```

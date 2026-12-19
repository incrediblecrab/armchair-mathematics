```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
constexpr int N=1<<18, T=8, T0=4; // First try 4 through 11 high-digit cells.
using Bank=array<W,T>;
static Bank qb[N],hb[N];
static W base[25][64];
static unsigned char lo[N],hi[N],sz[N];
vector<int> by[19];
int gl[18],posi[18],av[]={0,3,5,6,7};
int bit(U x){return __builtin_ctz(x);}
U nextset(U x){U b=x&-x,y=x+b;return y+(((x^y)/b)>>2);}
inline W perm(W x,int d){
    if(d&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
    if(d&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
    if(d&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);
    if(d&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);
    if(d&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);
    return d&32?(x<<32)|(x>>32):x;
}
struct Act{U tab[5][32];};
vector<pair<U,int>> cases;
void init(){
    for(int m=0;m<N;m++){sz[m]=__builtin_popcount(m);by[sz[m]].push_back(m);}
    array<int,5> p={0,1,2,3,4};vector<Act> acts;
    do{
        array<int,5> q={0,1,2,3,4};
        do{
            for(int tr=0;tr<2;tr++){
                Act a{};
                for(int i=0;i<5;i++)for(int s=1;s<32;s++){
                    int j=bit(s),k=tr?5*q[j]+p[i]:5*p[i]+q[j];
                    a.tab[i][s]=a.tab[i][s&(s-1)]|(1u<<k);
                }
                acts.push_back(a);
            }
        }while(next_permutation(q.begin()+1,q.begin()+4));
    }while(next_permutation(p.begin()+1,p.begin()+4));
    vector<unsigned char> seen(1u<<25);
    for(U s=N-1;s<(1u<<25);s=nextset(s)){
        if(seen[s])continue;int orb=0;
        for(auto& a:acts){
            U x=0;for(int i=0;i<5;i++)x|=a.tab[i][(s>>(5*i))&31];
            if(!seen[x]){seen[x]=1;orb++;}
        }
        cases.push_back({s,orb});
    }
    sort(cases.begin(),cases.end(),[](auto a,auto b){
        return U(a.first*2654435761u)<U(b.first*2654435761u);
    });
    if(cases.size()!=9552)abort();
}
struct Part{int n,s;};
void half(int off,array<vector<Part>,128>& bk){
    int sums[512]={},pk[9]={};
    for(int i=0;i<9;i++)for(int d=0;d<6;d++)pk[i]|=((gl[off+i]>>d)&1)<<(5*d);
    for(int m=0;m<512;m++){
        if(m)sums[m]=sums[m&(m-1)]+pk[bit(m)];
        int z=sz[m]&1;
        for(int d=0;d<6;d++)z|=((sums[m]>>(5*d))&1)<<(1+d);
        bk[z].push_back({sz[m],sums[m]});
    }
}
void prepare(U s){
    int k=0;
    for(U v=s;v;v&=v-1){int i=bit(v);posi[k]=i;gl[k++]=av[i/5]|(av[i%5]<<3);}
    fill(&base[0][0],&base[0][0]+25*64,W(0));
    array<vector<Part>,128> left,right;half(0,left);half(9,right);
    for(int k=0;k<128;k++)for(auto a:left[k])for(auto b:right[k]){
        int v=a.s+b.s,l=0,h=0;
        for(int d=0;d<6;d++){
            int t=(-int((v>>(5*d+1))&3))&3;
            l|=(t&1)<<d;h|=(t>>1)<<d;
        }
        base[(48-a.n-b.n)/2][l]|=W(1)<<h;
    }
    // Before the subset zeta transform, qb[V][t] consists of xor targets GU
    // compatible with this specific V and some binary P. Afterwards V can be
    // ANY subset of the supplied Q, chosen with full knowledge of Q.
    for(int m=0;m<N;m++){
        if(m){
            int p=m&(m-1),g=gl[bit(m)];
            lo[m]=lo[p]^g;hi[m]=hi[p]^(lo[p]&g);
        }
        for(int j=0;j<T;j++){
            int t=T0+j,i=2*t+sz[m];
            qb[m][j]=(i>=15&&i<=24)?perm(base[i][lo[m]],hi[m]):0;
            hb[m][j]=(sz[m]==t)?(W(1)<<lo[m]):0;
        }
    }
    // Cache-blocked exact union over submasks for BOTH independent flags.
    for(int b=0;b<N;b+=512){
        for(int stride=1;stride<512;stride*=2)
            for(int a=b;a<b+512;a+=2*stride)for(int i=a;i<a+stride;i++)
                for(int j=0;j<T;j++){
                    qb[i+stride][j]|=qb[i][j];hb[i+stride][j]|=hb[i][j];
                }
    }
    for(int stride=512;stride<N;stride*=2)
        for(int a=0;a<N;a+=2*stride)for(int i=a;i<a+stride;i++)
            for(int j=0;j<T;j++){
                qb[i+stride][j]|=qb[i][j];hb[i+stride][j]|=hb[i][j];
            }
}
int h,q,mh,mq;
long long visits,scans;
bool hits(const Bank& a,const Bank& b){
    W w=0;for(int j=0;j<T;j++)w|=a[j]&b[j];return w!=0;
}
// Every H in the range of interest is known exactly. If their banks all hit
// the common Q bank, we certify the entire Cartesian product in one pass.
bool check(int a,int b){
    visits++;
    Bank v=qb[by[q][a]];
    for(int i=a+1;i<b;i++)for(int j=0;j<T;j++)v[j]&=qb[by[q][i]][j];
    int fail=-1;
    for(int j=0;j<T&&T0+j<=h;j++)if(v[j]==~W(0))return true;
    if(mh>=0&&!hits(hb[mh],v))fail=mh;
    else for(int m:by[h]){
        scans++;
        if(!hits(hb[m],v)){fail=m;break;}
    }
    if(fail<0)return true;
    mh=fail;
    if(b-a==1){mq=by[q][a];return false;}
    int c=(a+b)/2;
    return check(a,c)&&check(c,b);
}
U to25(U m){U r=0;for(;m;m&=m-1)r|=1u<<posi[bit(m)];return r;}
// No restriction on |U| here: this explicitly checks all 2^h and 2^q
// high and middle subsets against the compatible low subsets.
bool fullEven(int H,int Q){
    W b[13]={};
    for(int u=H;;u=(u-1)&H){
        b[sz[u]]|=W(1)<<lo[u];if(!u)break;
    }
    for(int v=Q;;v=(v-1)&Q){
        for(int t=0;t<=h;t++){
            int i=2*t+sz[v];if(i<15||i>24)continue;
            if(perm(base[i][lo[v]],hi[v])&b[t])return true;
        }
        if(!v)break;
    }
    return false;
}
int main(){
    init();
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n=0,total=0,yes[13]={},yr[13]={},d0[13]={},shortfall[13]={};
    long long nv[13]={},ns[13]={};
    for(auto cs:cases){
        if(sec()>226)break;
        prepare(cs.first);
        for(h=9;h<=12;h++){
            q=33-2*h;mh=mq=-1;visits=scans=0;
            if(check(0,by[q].size())){yr[h]++;yes[h]+=cs.second;}
            else if(fullEven(mh,mq))shortfall[h]++;
            else{
                d0[h]++;
                if(d0[h]<=5)printf("EXACT EVEN MISS h=%d S=%u H=%u Q=%u caps=3+8*H+4*Q on S (zero elsewhere)\n",
                                   h,cs.first,to25(mh),to25(mq));
            }
            nv[h]+=visits;ns[h]+=scans;
        }
        n++;total+=cs.second;
        if(n==10||n==100)printf("pilot %d reps, %.3fs\n",n,sec());
    }
    printf("offline exact subset banks: reps=%d/9552 labeled=%d/480700 sec=%.2f\n",n,total,sec());
    for(h=9;h<=12;h++)printf("h=%d: all-H,Q even certificates %d reps / %d labeled; restricted-only misses=%d; actual D=0 misses=%d reps; bank nodes=%lld mask comparisons=%lld\n",
         h,yr[h],yes[h],shortfall[h],d0[h],nv[h],ns[h]);
}
"""
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "offline.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p / "offline.cpp"),
                    "-o", str(p / "offline")], check=True)
    subprocess.run([str(p / "offline")], check=True, timeout=250)
```

```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
constexpr U P=998244353, LM=(1u<<30)-1;
constexpr int B=32, NB=953, CAP=16384;
const W counts[]={0,1,14,300,6722,130812,1452935,9809476,41464285,
119458625,302637885,537014838,830821035,1274970432,2351799225ull};
const int rc[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};
struct Poly { U a[2][30]{}; };
struct Limb { W id; Poly h; };
vector<Limb> cat[15]; vector<U> tile[15];
U L[2][30], fillB[NB]; W bytesB[NB], buf[NB][CAP];
int low,high; W visited,stored,firstPairs,jointPairs,examined;
vector<W> targets; unsigned char filterA[1<<17];
auto started=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
U power(U a,U n){W r=1;for(;n;n>>=1,a=W(a)*a%P)if(n&1)r=r*a%P;return r;}
Poly mul(const Poly& x,int dx,const Poly& y,int dy){
    Poly v;
    for(int t=0;t<2;t++)for(int k=0;k<=dx+dy;k++){
        W s=0;for(int j=max(0,k-dx);j<=min(k,dy);j++)s+=W(x.a[t][k-j])*y.a[t][j];
        v.a[t][k]=s%P;
    }
    return v;
}
template<class F> void forest(int rem,int cap,int least,int rank,int dg,const Poly& g,W bits,F& f){
    if(!rem){f(g,bits,0,0);return;}
    if(rem>=least && rem<=cap){
        auto& row=cat[rem];
        for(int i=rem==least?rank:0;i<int(row.size());i++)
            f(mul(g,dg,row[i].h,rem),(bits<<(2*rem))|row[i].id,rem,i);
    }
    for(int j=least;j<=min(cap,rem/2);j++){
        auto& row=cat[j];
        for(int i=j==least?rank:0;i<int(row.size());i++)
            forest(rem-j,cap,j,i,dg+j,mul(g,dg,row[i].h,j),(bits<<(2*j))|row[i].id,f);
    }
}
void init(){
    Poly one;one.a[0][0]=one.a[1][0]=1;
    for(int t=0;t<2;t++){
        U d=1;
        for(int k=1;k<=29;k++){
            U v=(P+1-power(t?9:3,k))%P;assert(v);
            d=W(d)*v%P;L[t][k]=power(v,P-2);
        }
        assert(d==(t?722709936u:470743131u));
    }
    for(int n=1;n<=14;n++){
        auto add=[&](const Poly& g,W bits,int,int){
            Limb tree{bits<<1,{}};
            for(int t=0;t<2;t++){
                W s=0;for(int k=0;k<n;k++){
                    U x=g.a[t][k];s+=W(x)*L[t][1+k];tree.h.a[t][1+k]=x?P-x:0;
                }
                tree.h.a[t][0]=s%P;
            }
            cat[n].push_back(tree);
        };
        forest(n-1,n-1,1,0,0,one,1,add);
        auto& row=cat[n];assert(int(row.size())==rc[n]);
        sort(row.begin(),row.end(),[](auto& a,auto& b){return a.id<b.id;});
        tile[n].resize(((row.size()+B-1)/B)*2*(n+1)*B);
        for(size_t i=0;i<row.size();i++){
            assert(!i || row[i-1].id<row[i].id);
            for(int t=0;t<2;t++)for(int k=0;k<=n;k++)
                tile[n][(((i/B)*2+t)*(n+1)+k)*B+i%B]=row[i].h.a[t][k];
        }
    }
}
string name(int b){return "bucket-"+to_string(b);}
void flush(int b){
    int n=fillB[b];if(!n)return;
    FILE* f=fopen(name(b).c_str(),"ab");assert(f);
    assert(fwrite(buf[b],sizeof(W),n,f)==size_t(n));assert(!fclose(f));
    bytesB[b]+=W(8)*n;fillB[b]=0;
}
inline bool maybe(U a){U v=a&1048575;return filterA[v>>3]&(1u<<(v&7));}
template<int M> inline void dot(const U* h,const U* weights,W* s){
    fill_n(s,B,0);for(int k=0;k<=M;k++)for(int j=0;j<B;j++)s[j]+=W(weights[k])*h[k*B+j];
}
template<int M> void enumerate(){
    constexpr int R=28-M;
    auto& row=cat[M];auto& h=tile[M];
    Poly one;one.a[0][0]=one.a[1][0]=1;
    auto visit=[&](const Poly& g,W bits,int last,int rank){
        int from=last==M?rank:0,end=row.size();
        U w[2][M+1];
        for(int t=0;t<2;t++)for(int k=0;k<=M;k++){
            W x=0,y=0;
            for(int j=0;j<=min(R,15);j++)x+=W(g.a[t][j])*L[t][1+k+j];
            for(int j=16;j<=R;j++)y+=W(g.a[t][j])*L[t][1+k+j];
            w[t][k]=(x%P+y%P)%P;
        }
        for(int blk=from/B;blk<=(end-1)/B;blk++){
            int left=max(0,from-blk*B),right=min(B,end-blk*B);
            const U* hp=&h[size_t(blk)*2*(M+1)*B];
            W s[B],v[B];dot<M>(hp,w[0],s);
            bool useful=false;
            for(int j=left;j<right;j++){
                s[j]%=P;int b=s[j]>>20;
                useful|=(low<=b && b<high) || (!targets.empty() && maybe(s[j]));
            }
            W idx0=visited+blk*B+left-from,idx1=idx0+right-left;
            bool sample=idx0==0 || (idx0<=99999999 && 99999999<idx1);
            if(!useful && !sample)continue;
            dot<M>(hp+(M+1)*B,w[1],v);
            for(int j=left;j<right;j++){
                U a=s[j],b=v[j]%P;int bucket=a>>20;W key=(W(a)<<30)|b;
                if(bucket>=low && bucket<high){
                    buf[bucket][fillB[bucket]++]=key;if(fillB[bucket]==CAP)flush(bucket);
                    stored++;
                }
                W idx=idx0+j-left;
                if((sample && (idx==0 || idx==99999999)) ||
                   (!targets.empty() && maybe(a) && binary_search(targets.begin(),targets.end(),key))){
                    W id=(((bits<<(2*M))|row[blk*B+j].id)<<1);
                    if(idx==0)assert(id==240191980126426452ull && a==862083251 && b==179102963);
                    if(idx==99999999)assert(id==245927248728087936ull && a==932251714 && b==150154748);
                    if(binary_search(targets.begin(),targets.end(),key))
                        printf("HIT %u %u %llu %llu\n",a,b,(unsigned long long)idx,(unsigned long long)id);
                }
            }
        }
        visited+=end-from;
    };
    W prev=visited;forest(R,M,1,0,0,one,1,visit);assert(visited-prev==counts[M]);
}
void group(int bucket){
    if(!bytesB[bucket])return;
    size_t n=bytesB[bucket]/8;vector<W> x(n),y(n);
    auto path=name(bucket);FILE* f=fopen(path.c_str(),"rb");assert(f);
    assert(fread(x.data(),8,n,f)==n && fgetc(f)==EOF && !ferror(f));assert(!fclose(f));
    size_t off[257]{},ptr[256];
    for(W k:x){assert(int(k>>50)==bucket);off[1+((k>>42)&255)]++;}
    for(int j=0;j<256;j++)off[j+1]+=off[j];
    copy_n(off,256,ptr);for(W k:x)y[ptr[(k>>42)&255]++]=k;
    vector<U> seconds;
    for(int j=0;j<256;j++){
        U start[4097]{},cur[4096];auto begin=y.begin()+off[j],end=y.begin()+off[j+1];
        for(auto it=begin;it!=end;it++)start[1+((*it>>30)&4095)]++;
        for(int t=0;t<4096;t++){
            W m=start[t+1];firstPairs+=m*(m?m-1:0)/2;start[t+1]+=start[t];
        }
        copy_n(start,4096,cur);seconds.resize(end-begin);
        for(auto it=begin;it!=end;it++){
            U a=*it>>30,b=*it&LM,t=a&4095,i=cur[t]++;
            for(U k=start[t];k<i;k++)if(seconds[k]==b){
                printf("JOINT %u %u\n",a,b);jointPairs++;
            }
            seconds[i]=b;
        }
    }
    examined+=n;assert(!remove(path.c_str()));
}
int main(int argc,char** argv){
    assert(argc>=3 && (argc-3)%2==0);
    low=atoi(argv[1]);high=atoi(argv[2]);assert(0<=low && low<=high && high<=NB);
    for(int j=3;j<argc;j+=2){
        U a=stoul(argv[j]),b=stoul(argv[j+1]);assert(a<P && b<P);
        targets.push_back((W(a)<<30)|b);U v=a&1048575;filterA[v>>3]|=1u<<(v&7);
    }
    sort(targets.begin(),targets.end());setvbuf(stdout,nullptr,_IOLBF,0);init();
    void(*run[])()={nullptr,enumerate<1>,enumerate<2>,enumerate<3>,enumerate<4>,enumerate<5>,
        enumerate<6>,enumerate<7>,enumerate<8>,enumerate<9>,enumerate<10>,enumerate<11>,
        enumerate<12>,enumerate<13>,enumerate<14>};
    for(int m=1;m<=14;m++){
        run[m]();if(m>=10)printf("largest <= %d visited %llu stored %llu seconds %.2f\n",m,
            (unsigned long long)visited,(unsigned long long)stored,sec());
    }
    assert(visited==5469566585ull);
    for(int b=low;b<high;b++)flush(b);
    for(int b=low;b<high;b++){
        group(b);
        if((b+1-low)%32==0 || b+1==high)
            printf("GROUP [%d,%d) trees %llu first-pairs %llu joint-pairs %llu seconds %.2f\n",
                low,b+1,(unsigned long long)examined,(unsigned long long)firstPairs,
                (unsigned long long)jointPairs,sec());
    }
    assert(examined==stored);
}
'''
# Runs have fresh filesystems. Print a portable copy of just this search kernel.
print("KERNEL85", base64.b85encode(zlib.compress(src.encode(), 9)).decode(), flush=True)
with tempfile.TemporaryDirectory(prefix="ps29-range-", dir=".") as scratch:
    work = Path(scratch).resolve()
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                    "-", "-o", str(work/"search")], input=src, text=True, check=True)
    lo, hi = 0, 238
    free = shutil.disk_usage(work).free
    while hi > 1 and 8*5_469_566_585*hi/952 + 4*2**30 > free:
        hi //= 2
    assert 8*5_469_566_585*hi/952 + 4*2**30 <= free
    subprocess.run([str(work/"search"), str(lo), str(hi)], cwd=work, check=True, timeout=278)
```

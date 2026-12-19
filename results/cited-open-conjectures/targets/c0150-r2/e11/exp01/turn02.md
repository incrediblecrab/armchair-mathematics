```python
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ps29-", dir=".")).resolve()
print("workspace:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using W = uint64_t;
constexpr U P=998244353, mask20=(1u<<20)-1;
constexpr int B=32, NB=((P-1)>>20)+1;
U moments[2][30];
struct Poly { U a[2][30]{}; };
struct Limb { W code; Poly h; };
vector<Limb> catalog[15];
vector<U> tiled[15];
const W counts[]={0,1,14,300,6722,130812,1452935,9809476,41464285,
                  119458625,302637885,537014838,830821035,1274970432,2351799225ull};
const int rootedCounts[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};
W lo,hi,pos=0,seen=0,written=0;
bool recover;
string dest;
vector<U> buf[NB];
vector<W> targets;
vector<unsigned char> flagged;
size_t offsets[NB+1];
FILE* hits=nullptr;

U power(U a,U n) {
    W r=1;
    for (;n;n>>=1,a=W(a)*a%P) if(n&1) r=r*a%P;
    return U(r);
}
Poly mul(const Poly& x,int dx,const Poly& y,int dy) {
    Poly v;
    for(int t=0;t<2;t++) for(int k=0;k<=dx+dy;k++){
        W s=0;
        for(int j=max(0,k-dx);j<=min(k,dy);j++) s+=W(x.a[t][k-j])*y.a[t][j];
        v.a[t][k]=s%P; // at most dy+1 <= 15 terms
    }
    return v;
}
// Generate ascending (order, within-order rank) sequences. A nonfinal
// limb has size at most rem/2; the final limb uses the whole remainder.
template<class F> void forest(int rem,int cap,int least,int rank,int deg,
                              const Poly& g,W bits,F& visit) {
    if(!rem){visit(g,bits,0,0);return;}
    if(rem>=least && rem<=cap) {
        const auto& row=catalog[rem];
        for(int i=(rem==least?rank:0);i<int(row.size());i++)
            visit(mul(g,deg,row[i].h,rem),(bits<<(2*rem))|row[i].code,rem,i);
    }
    for(int j=least;j<=min(cap,rem/2);j++){
        const auto& row=catalog[j];
        for(int i=(j==least?rank:0);i<int(row.size());i++)
            forest(rem-j,cap,j,i,deg+j,mul(g,deg,row[i].h,j),
                   (bits<<(2*j))|row[i].code,visit);
    }
}
void init() {
    Poly one; one.a[0][0]=one.a[1][0]=1;
    for(int t=0;t<2;t++){
        U q=t?9:3, d=1;
        for(int j=1;j<=29;j++){
            U v=(P+1-power(q,j))%P;
            if(!v) throw runtime_error("singular evaluation");
            moments[t][j]=power(v,P-2); d=W(d)*v%P;
        }
        assert(d==(t?722709936u:470743131u));
    }
    for(int n=1;n<=14;n++){
        auto add=[&](const Poly& g,W bits,int,int){
            Limb tree{bits<<1,{}};
            for(int t=0;t<2;t++){
                W sum=0;
                for(int k=0;k<n;k++){
                    U x=g.a[t][k];
                    sum+=W(x)*moments[t][k+1];
                    tree.h.a[t][k+1]=x?P-x:0;
                }
                tree.h.a[t][0]=sum%P;
            }
            catalog[n].push_back(tree);
        };
        forest(n-1,n-1,1,0,0,one,1,add);
        auto& row=catalog[n];
        sort(row.begin(),row.end(),[](const Limb& a,const Limb& b){return a.code<b.code;});
        assert(int(row.size())==rootedCounts[n]);
        auto& h=tiled[n];
        h.resize(((row.size()+B-1)/B)*2*(n+1)*B);
        for(size_t i=0;i<row.size();i++){
            assert(!i || row[i-1].code<row[i].code);
            for(int t=0;t<2;t++) for(int k=0;k<=n;k++)
                h[(((i/B)*2+t)*(n+1)+k)*B+i%B]=row[i].h.a[t][k];
        }
    }
}
void checkedWrite(const void* ptr,size_t width,size_t count,FILE* f) {
    if(fwrite(ptr,width,count,f)!=count) throw runtime_error("short write");
}
void flushBucket(int b) {
    if(buf[b].empty()) return;
    FILE* f=fopen((dest+"/b"+to_string(b)).c_str(),"ab");
    if(!f) throw runtime_error("cannot open bucket");
    checkedWrite(buf[b].data(),sizeof(U),buf[b].size(),f);
    if(fclose(f)) throw runtime_error("bucket close failed");
    buf[b].clear();
}
void loadTargets() {
    ifstream f("candidates.bin",ios::binary|ios::ate);
    if(!f) throw runtime_error("missing candidates.bin");
    auto bytes=f.tellg(); assert(bytes>=0 && W(bytes)%8==0);
    targets.resize(W(bytes)/8); f.seekg(0);
    if(!f.read(reinterpret_cast<char*>(targets.data()),bytes)) throw runtime_error("bad target read");
    assert(is_sorted(targets.begin(),targets.end()));
    flagged.resize((W(P)+7)/8);
    for(W key:targets){
        W a=key>>12; assert(a<P);
        flagged[a>>3]|=1u<<(a&7);
    }
    for(int b=0;b<=NB;b++)
        offsets[b]=lower_bound(targets.begin(),targets.end(),W(b)<<32)-targets.begin();
    hits=fopen((dest+"/hits").c_str(),"wb");
    if(!hits) throw runtime_error("cannot open hits");
}
template<int M> inline void dot(const U* h,const U* weights,W* sums) {
    fill_n(sums,B,0);
    for(int k=0;k<=M;k++) for(int j=0;j<B;j++)
        sums[j]+=W(weights[k])*h[k*B+j];
}
template<int M> void enumerate() {
    constexpr int R=28-M;
    const auto& row=catalog[M];
    const auto& h=tiled[M];
    Poly one; one.a[0][0]=one.a[1][0]=1;
    auto visit=[&](const Poly& g,W bits,int lastSize,int lastRank) {
        int begin=lastSize==M?lastRank:0, end=int(row.size());
        W base=pos; pos+=end-begin;
        if(pos<=lo || base>=hi) return;
        int from=begin+int(max(lo,base)-base);
        int until=begin+int(min(hi,pos)-base);
        U weights[2][M+1];
        for(int t=0;t<2;t++) for(int k=0;k<=M;k++){
            W x=0,y=0;
            for(int j=0;j<=min(R,15);j++) x+=W(g.a[t][j])*moments[t][1+k+j];
            for(int j=16;j<=R;j++) y+=W(g.a[t][j])*moments[t][1+k+j];
            weights[t][k]=(x%P+y%P)%P;
        }
        for(int block=from/B;block<=(until-1)/B;block++){
            int left=max(0,from-block*B), right=min(B,until-block*B);
            const U* hp=&h[size_t(block)*2*(M+1)*B];
            W s[B],v[B];
            dot<M>(hp,weights[0],s);
            bool useful=!recover;
            for(int j=left;j<right;j++){
                s[j]%=P;
                if(recover && (flagged[s[j]>>3]&(1u<<(s[j]&7)))) useful=true;
            }
            if(!useful) continue;
            dot<M>(hp+(M+1)*B,weights[1],v);
            for(int j=left;j<right;j++){
                U a=U(s[j]), b=U(v[j]%P), bucket=a>>20;
                int i=block*B+j;
                W id=(((bits<<(2*M))|row[i].code)<<1);
                W index=base+(i-begin);
                if(index==lo || index==hi-1)
                    cout<<"sample "<<index<<" "<<id<<" "<<a<<" "<<b<<"\n";
                if(recover){
                    if(!(flagged[a>>3]&(1u<<(a&7)))) continue;
                    W prefix=(W(a)<<12)|(b&4095);
                    if(!binary_search(targets.begin()+offsets[bucket],
                                      targets.begin()+offsets[bucket+1],prefix)) continue;
                    W pair[]={(W(a)<<30)|b,id};
                    checkedWrite(pair,sizeof(W),2,hits);
                } else {
                    buf[bucket].push_back(((a&mask20)<<12)|(b&4095));
                    if(buf[bucket].size()==8192) flushBucket(bucket);
                }
                written++;
            }
        }
        seen+=until-from;
    };
    forest(R,M,1,0,0,one,1,visit);
}
int main(int argc,char** argv){
    if(argc!=5) return 2;
    lo=stoull(argv[1]);hi=stoull(argv[2]);dest=argv[3];
    string mode=argv[4]; assert(mode=="prefix"||mode=="recover");
    recover=mode=="recover"; assert(lo<hi && hi<=5469566585ull);
    init();
    if(recover) loadTargets();
    else for(auto& b:buf) b.reserve(8192);
    void (*run[])()={nullptr,enumerate<1>,enumerate<2>,enumerate<3>,enumerate<4>,
        enumerate<5>,enumerate<6>,enumerate<7>,enumerate<8>,enumerate<9>,enumerate<10>,
        enumerate<11>,enumerate<12>,enumerate<13>,enumerate<14>};
    for(int m=1;m<=14;m++){
        W next=pos+counts[m];
        if(lo<next && pos<hi) {run[m]();assert(pos==next);}
        else pos=next;
    }
    assert(pos==5469566585ull && seen==hi-lo);
    if(recover) {if(fclose(hits)) throw runtime_error("hits close failed");}
    else {for(int b=0;b<NB;b++) flushBucket(b);assert(written==seen);}
    cout<<"completed "<<mode<<" "<<lo<<" "<<hi<<" visited "<<seen<<" wrote "<<written<<"\n";
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler
t = time.monotonic()
build = subprocess.run([compiler, "-x", "c++", "-std=c++17", "-O3", "-march=native",
                        "-o", str(work/"sieve"), "-"], input=src, text=True, capture_output=True)
if build.returncode:
    print(build.stderr)
    build.check_returncode()
print("compile seconds:", round(time.monotonic()-t, 2), flush=True)

lo, hi = 0, 100_000_000
dest = work/f"p{lo}-{hi}"
dest.mkdir()
t = time.monotonic()
run = subprocess.run([str(work/"sieve"), str(lo), str(hi), str(dest), "prefix"],
                     cwd=work, text=True, stdout=subprocess.PIPE, check=True)
print(run.stdout, end="")
assert sum(f.stat().st_size for f in dest.iterdir()) == 4*(hi-lo)
p = 998244353

def check(tree_id, q):
    chars = iter(f"{tree_id:b}")
    L = [0]+[pow((1-pow(q,i,p))%p, -1, p) for i in range(1,30)]
    def node():
        g = [0,1]
        for c in chars:
            if c == "0":
                return sum(x*L[i] for i,x in enumerate(g))%p, g
            s, child = node()
            h = [s]+[-x for x in child[1:]]
            v = [0]*(len(g)+len(h)-1)
            for i,x in enumerate(g):
                for j,y in enumerate(h):
                    v[i+j] += x*y
            g = [x%p for x in v]
        raise ValueError("unclosed tree")
    assert next(chars)=="1"
    result, g = node()
    assert len(g)==30 and next(chars,None) is None
    return result

for line in run.stdout.splitlines():
    if line.startswith("sample "):
        index,tree,a,b = map(int,line.split()[1:])
        assert (check(tree,3),check(tree,9)) == (a,b)
print("pilot seconds:", round(time.monotonic()-t,2), "prefix bytes:", 4*(hi-lo),
      "remaining free GiB:", round(shutil.disk_usage(work).free/2**30,1))
```

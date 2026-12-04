```python
from pathlib import Path
import subprocess, sys

work = Path("/home/runner/work/_temp/w/ps27-a4b0x7lp")
assert (work / "catalog.npz").is_file() and (work / "factors.u64").is_file()
(work / "scan.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using W = __uint128_t;
constexpr U M=(U(1)<<61)-1;
constexpr int R[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486};
constexpr U N[]={0,1,13,246,4609,71907,642840,3662408,12611015,35425962,
                 71036481,114713313,179139642,333757023};
constexpr int B=128, K=4096;
using Poly=array<U,28>;
vector<array<U,14>> factor;
int first[15], ids[27];
U moment[27], low, high, ordinal=0, emitted=0;
string dir;
bool findmode;
vector<U> wanted;
array<bool,B> relevant{};
array<FILE*,B> fp{};
array<int,B> used{};
static U buf[B][K];

inline U red(W x) {
    U v=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    v=(v&M)+(v>>61);
    return v>=M ? v-M : v;
}
U power(U a,U e) {
    U v=1;
    while(e) { if(e&1) v=red(W(v)*a); a=red(W(a)*a); e>>=1; }
    return v;
}
void flush(int b) {
    if(!used[b]) return;
    if(!fp[b]) {
        char name[32]; snprintf(name,sizeof name,"/b%03d.u64",b);
        fp[b]=fopen((dir+name).c_str(),"wb");
        if(!fp[b]) throw runtime_error("bucket open failed");
    }
    if(fwrite(buf[b],sizeof(U),used[b],fp[b])!=size_t(used[b]))
        throw runtime_error("bucket write failed");
    used[b]=0;
}
inline void put(U v) {
    int b=v>>54;
    buf[b][used[b]++]=v;
    if(used[b]==K) flush(b);
}
void show(char tag,int h,U ord,U v,int depth,int last) {
    cout<<tag<<' '<<h<<' '<<ord<<' '<<v;
    for(int k=0;k<depth;++k) cout<<' '<<ids[k];
    cout<<' '<<last<<'\n';
}
template<int H>
inline U dot(const array<U,14>& a,const array<U,14>& w) {
    W x=0;
    for(int j=0;j<=H;++j) x+=W(a[j])*w[j];
    return red(x);
}
template<int H>
void row(int lo,const Poly& a,int depth) {
    int start=max(lo,first[H]), stop=first[H+1];
    U base=ordinal;
    ordinal+=stop-start;
    U l=max(base,low), r=min(ordinal,high);
    if(l>=r) return;
    array<U,14> w{};
    for(int j=0;j<=H;++j) {
        W x=0;
        for(int i=0;i<=26-H;++i) x+=W(a[i])*moment[i+j];
        w[j]=red(x);
    }
    int begin=start+int(l-base), end=start+int(r-base);
    if(findmode) {
        for(int i=begin;i<end;++i) {
            U v=dot<H>(factor[i],w);
            if(relevant[v>>54] && binary_search(wanted.begin(),wanted.end(),v))
                show('H',H,base+(i-start),v,depth,i);
        }
    } else {
        for(int i=begin;i<end;++i) put(dot<H>(factor[i],w));
        for(U k : {low,low+(high-low)/2,high-1}) if(l<=k && k<r) {
            int i=start+int(k-base);
            show('S',H,k,dot<H>(factor[i],w),depth,i);
        }
    }
    emitted+=end-begin;
}
template<int H>
void walk(int rem,int lo,const Poly& a,int depth) {
    if(!rem) { row<H>(lo,a,depth); return; }
    int deg=26-H-rem;
    for(int s=1;s<=min(rem,H);++s) {
        if(rem!=s && rem-s<s) continue;
        for(int i=max(lo,first[s]);i<first[s+1];++i) {
            Poly c;
            for(int k=0;k<=deg+s;++k) {
                W v=0;
                for(int j=max(0,k-deg);j<=min(k,s);++j) v+=W(a[k-j])*factor[i][j];
                c[k]=red(v);
            }
            ids[depth]=i;
            walk<H>(rem-s,i,c,depth+1);
        }
    }
}
int main(int argc,char** argv) {
    assert(argc==5 || argc==6);
    int h=stoi(argv[1]); low=stoull(argv[2]); high=stoull(argv[3]); dir=argv[4];
    assert(h>=1 && h<=13 && low<high && high<=N[h]);
    findmode=argc==6;
    if(findmode) {
        ifstream f(argv[5]); U v;
        while(f>>v) { assert(v<M); wanted.push_back(v); relevant[v>>54]=true; }
        assert(f.eof() && !wanted.empty()); sort(wanted.begin(),wanted.end());
    }
    for(int s=1;s<=13;++s) first[s+1]=first[s]+R[s];
    factor.resize(first[14]);
    ifstream f("factors.u64",ios::binary);
    static_assert(sizeof(factor[0])==14*sizeof(U));
    f.read(reinterpret_cast<char*>(factor.data()),factor.size()*sizeof(factor[0]));
    assert(f && f.peek()==EOF);
    U d=1,qk=1;
    for(int k=0;k<27;++k) {
        qk=red(W(qk)*3);
        U den=(1+M-qk)%M;
        assert(den);
        moment[k]=power(den,M-2);
        assert(red(W(den)*moment[k])==1);
        d=red(W(d)*den);
    }
    assert(d==298246657270781163ULL);
    Poly one{}; one[0]=1;
    #define CASE(H) case H: walk<H>(26-H,0,one,0); break;
    switch(h) { CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
                CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) }
    assert(ordinal==N[h] && emitted==high-low);
    for(int b=0;b<B;++b) {
        flush(b);
        if(fp[b] && fclose(fp[b])!=0) throw runtime_error("bucket close failed");
    }
    cout<<"OK "<<h<<' '<<low<<' '<<high<<' '<<ordinal<<' '<<emitted<<'\n';
}
''')
subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "scan.cpp", "-o", "scan"],
               cwd=work, check=True, timeout=45)

(work / "generate.py").write_text(r'''
import sys, time, tempfile, subprocess, shutil
from functools import lru_cache
from pathlib import Path
import numpy as np

work=Path(__file__).resolve().parent
M=2**61-1
L=[pow((1-3**k)%M,-1,M) for k in range(1,28)]
N=[0,1,13,246,4609,71907,642840,3662408,12611015,35425962,71036481,
   114713313,179139642,333757023]
C=np.load(work/"catalog.npz")
children=C["children"]
sizes=C["sizes"]
step=24_000_000

def product(t):
    a=[1]
    for i in t:
        b=branch(i)
        c=[0]*(len(a)+len(b)-1)
        for j,x in enumerate(a):
            for k,y in enumerate(b):
                c[j+k]+=x*y
        a=[x%M for x in c]
    return a

@lru_cache(None)
def branch(i):
    a=product([int(j) for j in children[i] if j>=0])
    return [sum(x*y for x,y in zip(a,L))%M]+[-x%M for x in a]

def chunks():
    for h in range(1,14):
        for lo in range(0,N[h],step):
            hi=min(lo+step,N[h])
            yield h,lo,hi,work/f"run-{h:02}-{lo:09}-{hi:09}"

def main():
    deadline=time.monotonic()+float(sys.argv[1])
    for h,lo,hi,dest in chunks():
        if dest.exists(): continue
        if deadline-time.monotonic()<15: break
        if shutil.disk_usage(work).free<8*(hi-lo)+512_000_000:
            raise OSError("insufficient free disk for next shard")
        with tempfile.TemporaryDirectory(prefix="stage-",dir=work) as stage:
            out=Path(stage)/"out"
            out.mkdir()
            try:
                p=subprocess.run([str(work/"scan"),str(h),str(lo),str(hi),str(out)],
                                 cwd=work,capture_output=True,text=True,check=True,
                                 timeout=deadline-time.monotonic())
            except subprocess.TimeoutExpired:
                print("time budget reached; incomplete shard discarded",h,lo,flush=True)
                break
            except subprocess.CalledProcessError as e:
                print(e.stdout,e.stderr,flush=True)
                raise
            lines=p.stdout.splitlines()
            assert lines[-1]==f"OK {h} {lo} {hi} {N[h]} {hi-lo}"
            assert len(lines)==4
            for line in lines[:-1]:
                tag,sh,ord_,v,*t=line.split()
                t=list(map(int,t))
                assert tag=="S" and int(sh)==h and t==sorted(t)
                assert sum(int(sizes[i]) for i in t)==26 and int(sizes[t[-1]])==h
                a=product(t)
                assert len(a)==27 and sum(x*y for x,y in zip(a,L))%M==int(v)
            assert sum(p.stat().st_size for p in out.glob("b*.u64"))==8*(hi-lo)
            (out/"samples.txt").write_text(p.stdout)
            out.rename(dest)
        print("completed largest branch",h,"ordinals",lo,hi,flush=True)
    total=sum(hi-lo for h,lo,hi,d in chunks() if d.is_dir())
    print("persisted residues:",total,"of",sum(N),flush=True)

if __name__=="__main__": main()
''')
subprocess.run([sys.executable, "generate.py", "210"], cwd=work, check=True, timeout=225)
```

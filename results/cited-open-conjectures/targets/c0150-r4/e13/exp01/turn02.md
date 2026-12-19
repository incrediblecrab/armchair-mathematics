```python
from pathlib import Path
import math, os, shutil, subprocess, sys, time
import numpy as np

work = Path("ps29-qlq73el2").resolve(strict=True)
M = (1 << 61) - 1
with np.load(work / "branches.npz") as b:
    with (work / "input3.bin").open("wb") as f:
        for name in ("start", "end"):
            b[name].astype("<i4").tofile(f)
        np.array([pow(1-3**j, -1, M) for j in range(1,30)], dtype="<u8").tofile(f)
        b["Q3"].astype("<u8").tofile(f)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U M=(U(1)<<61)-1;
constexpr int B=8192;
const U counts[]={0,1,14,300,6722,130812,1452935,9809476,41464285,
                  119458625,302637885,537014838,830821035,1274970432,2351799225ULL};
int st[15],en[15],ids[30]; U h[30],pos,loRank,hiRank,computed;
vector<array<U,15>> Q;
vector<int> sz; vector<U> vals,targets;
bool finding=false;
inline U red(W x){
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61); return y>=M?y-M:y;
}
template<int S> inline U dot(const U* a,const U* b){
    W x=0;
    for(int j=0;j<=S;++j)x+=W(a[j])*b[j];
    return red(x);
}
template<int S> void emit(int d){
    int first=max(st[S],d?ids[d-1]:0);
    U base=pos; pos+=en[S]-first;
    if(base>=hiRank || pos<=loRank)return;
    U a[30]={1},w[15]; int deg=0;
    for(int t=0;t<d;++t){
        int id=ids[t],k=sz[id]; const U* b=Q[id].data();
        for(int j=deg+k;j>=0;--j){
            W x=0;
            for(int v=max(0,j-deg);v<=min(k,j);++v)x+=W(b[v])*a[j-v];
            a[j]=red(x);
        }
        deg+=k;
    }
    if(deg!=28-S)throw logic_error("prefix degree");
    for(int j=0;j<=S;++j){
        // Up to 28 products: still below 2^128.
        W x=0; for(int k=0;k<=deg;++k)x+=W(a[k])*h[1+k+j];
        w[j]=red(x);
    }
    int begin=first+int(max(base,loRank)-base),end=first+int(min(pos,hiRank)-base);
    for(int id=begin;id<end;++id){
        U v=dot<S>(w,Q[id].data());
        if(!finding)vals.push_back(v);
        else if(targets.empty() || find(targets.begin(),targets.end(),v)!=targets.end()){
            cout<<base+(id-first)<<" "<<v;
            for(int t=0;t<d;++t)cout<<" "<<ids[t];
            cout<<" "<<id<<"\n";
        }
    }
    computed+=end-begin;
}
template<int S> void forest(int rem,int low,int d){
    if(!rem){emit<S>(d);return;}
    if(rem<=S)
        for(int i=max(low,st[rem]);i<en[rem] && pos<hiRank;++i){
            ids[d]=i;emit<S>(d+1);
        }
    for(int i=low;i<en[min(S,rem/2)] && pos<hiRank;++i){
        ids[d]=i;forest<S>(rem-sz[i],i,d+1);
    }
}
template<int S> void group(){
    U base=pos;
    if(base+counts[S]<=loRank)pos+=counts[S];
    else if(base<hiRank){
        forest<S>(28-S,0,0);
        if(hiRank>=base+counts[S] && pos!=base+counts[S])throw logic_error("class count");
    }
    if constexpr(S<14){if(pos<hiRank)group<S+1>();}
}
void packrun(const string& path){
    uint32_t ix[B+1]={},coarse[64]={},dst[B]; vector<U> tmp(vals.size());
    for(U v:vals)++ix[1+(v>>48)];
    for(int j=1;j<=B;++j)ix[j]+=ix[j-1];
    if(ix[B]!=vals.size())throw logic_error("run count");
    for(int j=0;j<64;++j)coarse[j]=ix[j*128];
    for(U v:vals)tmp[coarse[v>>55]++]=v;
    copy(ix,ix+B,dst);
    char* out=reinterpret_cast<char*>(vals.data());
    for(U v:tmp)memcpy(out+size_t(6)*dst[v>>48]++,&v,6);
    ofstream f(path,ios::binary);f.exceptions(ios::badbit|ios::failbit);
    f.write(reinterpret_cast<char*>(ix),sizeof(ix));f.write(out,6*vals.size());f.close();
}
int main(int argc,char** argv){
    if(argc<5)throw runtime_error("input mode lo hi [output or targets]");
    uint16_t one=1;if(*(char*)&one!=1)throw runtime_error("little endian required");
    ifstream f(argv[1],ios::binary);f.exceptions(ios::badbit|ios::failbit);
    f.read((char*)st,sizeof(st));f.read((char*)en,sizeof(en));f.read((char*)(h+1),29*8);
    Q.resize(en[14]);sz.resize(en[14]);
    f.read((char*)Q.data(),Q.size()*sizeof(Q[0]));
    for(int s=1;s<=14;++s)fill(sz.begin()+st[s],sz.begin()+en[s],s);
    loRank=stoull(argv[3]);hiRank=stoull(argv[4]);
    if(hiRank<=loRank || hiRank>5469566585ULL)throw runtime_error("rank bounds");
    string mode=argv[2];
    if(mode=="find"){
        finding=true;for(int i=5;i<argc;++i)targets.push_back(stoull(argv[i]));
    }else if(mode=="gen" && argc==6 && hiRank-loRank<=(1ULL<<24))vals.reserve(hiRank-loRank);
    else throw runtime_error("mode or run size");
    group<1>();
    if(computed!=hiRank-loRank)throw logic_error("incomplete interval");
    if(!finding)packrun(argv[5]);
}
'''
(work/"enum.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native",str(work/"enum.cpp"),"-o",str(work/"enum")],check=True)
cmd = [str(work/"enum"), str(work/"input3.bin")]
total = 5469566585
ranks = [0,14,300,7036,7037,119458625,2198765432,total-1]
with np.load(work/"branches.npz") as b:
    qtab, starts = b["Q3"], b["start"].tolist()
    h = [pow(1-3**j,-1,M) for j in range(1,30)]
    for rank in ranks:
        r,v,*ids = map(int,subprocess.check_output(cmd+["find",str(rank),str(rank+1)]).split())
        a = [1]
        assert ids == sorted(ids)
        for i in ids:
            s = max(j for j in range(1,15) if starts[j]<=i)
            t = [0]*(len(a)+s)
            for k,x in enumerate(a):
                for j,y in enumerate(qtab[i,:s+1].tolist()):
                    t[k+j] += x*y
            a = [z%M for z in t]
        assert r==rank and len(a)==29 and sum(x*y for x,y in zip(a,h))%M==v
        print("checked rank, P(3):",r,v,flush=True)

driver = r'''
from pathlib import Path
import os, shutil, subprocess, sys, time
w=Path(__file__).resolve().parent
total=5469566585; K=1<<23; B=8192
t0=time.monotonic(); budget=float(sys.argv[1]); done=0; worst=0
for i,a in enumerate(range(0,total,K)):
    e=min(total,a+K); path=w/f"run-{i:04d}.bin"; length=(B+1)*4+(e-a)*6
    if path.exists():
        if path.stat().st_size!=length: raise RuntimeError(f"bad completed run {i}")
        done+=e-a; continue
    if time.monotonic()-t0+max(8,1.5*worst)>budget: break
    if shutil.disk_usage(w).free<length+10*2**30:
        print("storage reserve reached"); break
    t=time.monotonic()
    tmp=path.with_suffix(".part")
    subprocess.run([str(w/"enum"),str(w/"input3.bin"),"gen",str(a),str(e),str(tmp)],check=True)
    if tmp.stat().st_size!=length: raise RuntimeError("short output")
    os.replace(tmp,path); done+=e-a; worst=max(worst,time.monotonic()-t)
    if i%16==0: print("completed run",i,"through rank",e-1,flush=True)
print("pooled generation:",done,"of",total,"elapsed",round(time.monotonic()-t0,2),
      "slowest run seconds",round(worst,2),"free GiB",round(shutil.disk_usage(w).free/2**30,1),flush=True)
'''
(work/"generate.py").write_text(driver)
subprocess.run([sys.executable,str(work/"generate.py"),"190"],check=True)
```

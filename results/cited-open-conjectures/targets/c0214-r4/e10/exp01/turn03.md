```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from time import monotonic

# All absent-tip lower endpoints are masks on parts 1,...,w-1.
# All present-tip upper endpoints are (w, parts(mask)). A zero table
# entry denotes a noninterval or a disconnected interval.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = __int128_t;
using U = __uint128_t;
struct Hash {
    size_t operator()(Z x) const {
        U u = U(x);
        uint64_t a = uint64_t(u), b = uint64_t(u >> 64);
        a ^= b + 0x9e3779b97f4a7c15ULL + (a<<6) + (a>>2);
        a ^= a>>30; a *= 0xbf58476d1ce4e5b9ULL;
        a ^= a>>27; a *= 0x94d049bb133111ebULL;
        return a ^ (a>>31);
    }
};
string dec(Z x) {
    if (x<0) return "-"+dec(-x);
    if (!x) return "0";
    string s;
    while(x) { s.push_back(char('0'+x%10)); x/=10; }
    reverse(s.begin(),s.end());
    return s;
}
string dyad(Z x,int d) {
    if (!x) return "0";
    while(d && !(x%2)) {x/=2; --d;}
    return dec(x)+(d?"/"+dec(Z(1)<<d):"");
}
struct Part {
    array<int,20> a{};
    int len=0, size=0;
};
vector<int> neighbors(int m,int L,bool up) {
    vector<int> flips;
    for(int j=0;j<L;++j){
        int b=1<<j;
        if(up && !(m&b) && (!j || (m&(b>>1))))
            flips.push_back(j? b|(b>>1): b);
        if(!up && (m&b) && (!j || !(m&(b>>1))))
            flips.push_back(j? b|(b>>1): b);
    }
    vector<int> to(1<<flips.size());
    to[0]=m;
    for(int s=1;s<int(to.size());++s)
        to[s]=to[s&(s-1)]^flips[__builtin_ctz(s)];
    for(int s=1;s<int(to.size());++s)
        to[s]=(__builtin_parity(s)?1:-1)*(to[s]+1);
    to.erase(to.begin());
    return to;
}
bool geometry(const Part& A,const Part& T,int& lo,int& hi) {
    if(A.len>T.len) return false;
    bool ended=false;
    int pl=-1,pr=-1,last=-1;
    lo=hi=0;
    for(int i=0;i<T.len;++i) {
        if(A.a[i]>T.a[i]) return false;
        if(A.a[i]==T.a[i]) {ended=true;continue;}
        int l=i+A.a[i],r=i+T.a[i]-1;
        if(ended || (i && (l>pr || r<pl))) return false;
        if(!i) lo+=(l!=r);
        else {
            lo+=(l<pl || l>pr);
            if(i>1) hi+=(pr<l || pr>r);
        }
        pl=l;pr=r;last=i;
    }
    hi+=(last>0);
    return last>=0;
}
string part(const Part& p) {
    string s="(";
    for(int i=0;i<p.len;++i) s+=(i?",":"")+to_string(p.a[i]);
    return s+")";
}
int main(int argc,char** argv) {
    int w=stoi(argv[1]), k=stoi(argv[2]),L=w-1,d=1<<L;
    int D=w*(w+1)/2-1;
    assert(D<=110 && w<=15);
    Z unit=Z(1)<<D, cap=Z(1)<<110;
    vector<Part> lower(d),upper(d);
    vector<vector<int>> inc(d),decr(d);
    for(int i=0;i<d;++i) {
        auto& p=lower[i];
        for(int j=L;j;--j) if(i & (1<<(j-1))) {p.a[p.len++]=j;p.size+=j;}
        auto& t=upper[i];t.a[t.len++]=w;t.size=w+p.size;
        copy_n(p.a.begin(),p.len,t.a.begin()+1);t.len+=p.len;
        inc[i]=neighbors(i,L,true);decr[i]=neighbors(i,L,false);
    }
    vector<uint32_t> table(size_t(d)*d);
    vector<Z> values{0,unit};
    unordered_map<Z,uint32_t,Hash> ids{{0,0},{unit,1}};
    Z mn=cap,mx=-cap,hmn=cap,fmin=cap;
    long long total=0,pos=0,attain=0,high=0,highpos=0,highattain=0;
    long long negF[2]{},zeroF[2]{};
    int ctmax=-1,mt=0,mm=0,ft=0,fm=0,hm=0,ht=0;
    array<Z,4> breakdown{};
    vector<long long> both(w+1),positive(w+1);
    for(int t=0;t<d;++t){
        const auto& T=upper[t];
        auto row=table.data()+size_t(t)*d;
        for(int m=d-1;m>=0;--m) {
            const auto& A=lower[m];
            int lo,hi;
            if(!geometry(A,T,lo,hi))continue;
            int n=T.size-A.size;
            Z y=unit;
            if(n!=1) {
                Z od0=0,ev0=0,od1=0,ev1=0;
                int ct=0;
                for(int s:inc[m]) {
                    auto id=row[abs(s)-1];
                    ct+=(id!=0);
                    (s>0?od0:ev0)+=values[id];
                }
                for(int s:decr[t]) {
                    auto id=table[size_t(abs(s)-1)*d+m];
                    ct+=(id!=0);
                    (s>0?od1:ev1)+=values[id];
                }
                Z u=od0-ev0,v=od1-ev1;
                // At most 2^L terms per side, each <= 2^110 in
                // absolute value, so signed 128-bit sums are exact.
                assert(!((u+v)%2));
                y=(u+v)/2;
                assert(-cap<=y && y<=cap);
                negF[0]+=(u<0);negF[1]+=(v<0);
                zeroF[0]+=(u==0);zeroF[1]+=(v==0);
                if(min(u,v)<fmin){fmin=min(u,v);ft=t;fm=m;}
                if(min(lo,hi)>=k && ct>ctmax) {
                    ctmax=ct;mt=t;mm=m;breakdown={od0,ev0,od1,ev1};
                }
            }
            auto entry=ids.emplace(y,uint32_t(values.size()));
            if(entry.second)values.push_back(y);
            row[m]=entry.first->second;
            ++total;pos+=(y>0);mx=max(mx,y);
            if(y<mn){mn=y;attain=0;}
            attain+=(y==mn);
            if(y<0) {
                cout<<"NEGATIVE H "<<part(T)<<" / "<<part(A)<<" H(1/2)="<<dyad(y,D)<<endl;
                return 0;
            }
            ++both[min(lo,hi)];positive[min(lo,hi)]+=(y>0);
            if(min(lo,hi)>=k){
                ++high;highpos+=(y>0);
                if(y<hmn){hmn=y;highattain=0;ht=t;hm=m;}
                highattain+=(y==hmn);
            }
        }
    }
    cout<<"w="<<w<<" connected="<<total<<" positive="<<pos
        <<" distinct_midpoints="<<values.size()-1<<" minimum="<<dyad(mn,D)
        <<" minimizers="<<attain<<" maximum="<<dyad(mx,D)<<endl;
    cout<<"histogram of min(eligible_min,eligible_max):";
    for(int i=0;i<=w;++i)if(both[i])cout<<" "<<i<<":"<<both[i];
    cout<<"\nhigh threshold="<<k<<" count="<<high<<" positive="<<highpos
        <<" minimum="<<dyad(hmn,D)<<" minimizers="<<highattain
        <<" example="<<part(upper[ht])<<" / "<<part(lower[hm])<<endl;
    cout<<"nonsingleton negative deletion sums MIN,MAX="<<negF[0]<<","<<negF[1]
        <<" zero sums="<<zeroF[0]<<","<<zeroF[1]<<" least individual sum="<<dyad(fmin,D)
        <<" at "<<part(upper[ft])<<" / "<<part(lower[fm])<<endl;
    cout<<"most nonzero subset terms in high stratum="<<ctmax<<" for "
        <<part(upper[mt])<<" / "<<part(lower[mm])<<"; MIN odd,even, MAX odd,even:";
    for(auto z:breakdown)cout<<" "<<dyad(z,D);
    cout<<endl;
    if(w==12)assert(total==1494240 && attain==1352078 && mn*(1<<(w-1))==unit);
}
"""
cc = next((shutil.which(c) for c in ("c++","g++","clang++") if shutil.which(c)),None)
if cc is None:
    print("Native compiler unavailable; previous exact polynomial batches remain valid.")
else:
    start = monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp)/"mid.cpp", Path(tmp)/"mid"
        cpp.write_text(src)
        build = subprocess.run([cc,"-O3","-std=c++17",str(cpp),"-o",str(exe)],
                               capture_output=True,text=True,timeout=30)
        if build.returncode:
            print(build.stderr[:3000])
        else:
            for w,k in [(12,5),(13,5),(14,6)]:
                try:
                    p = subprocess.run([str(exe),str(w),str(k)],capture_output=True,
                                       text=True,timeout=max(1,270-(monotonic()-start)))
                    print(p.stdout, p.stderr, "exit", p.returncode, flush=True)
                    if p.returncode or "NEGATIVE H" in p.stdout:
                        break
                except subprocess.TimeoutExpired:
                    print("width",w,"incomplete; not counted")
                    break
```

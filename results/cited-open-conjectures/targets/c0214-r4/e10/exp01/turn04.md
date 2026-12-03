```python
import shutil
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

# Compute the entire polynomial by corner deletion. Interning uses a hash
# only for lookup: equality is always checked on the full coefficient vector.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr int K=32;
using Poly=array<I,K>;
constexpr I cap=I(1)<<46;
string dec(Z x){
    if(x<0)return "-"+dec(-x);
    if(!x)return "0";
    string s;
    while(x){s.push_back('0'+int(x%10)); x/=10;}
    reverse(s.begin(),s.end());return s;
}
string frac(Z x,Z y){
    Z a=x<0?-x:x,b=y;
    while(b){Z t=a%b;a=b;b=t;}
    return dec(x/a)+"/"+dec(y/a);
}
struct Part{array<int,18> a{};int len=0,n=0;};
string show(const Part&p){
    string s="(";
    for(int i=0;i<p.len;i++)s+=(i?",":"")+to_string(p.a[i]);
    return s+")";
}
bool connected(const Part&a,const Part&t){
    if(a.len>t.len)return false;
    int pl=-1,pr=-1;bool ended=false;
    for(int i=0;i<t.len;i++){
        if(a.a[i]>t.a[i])return false;
        if(a.a[i]==t.a[i]){ended=true;continue;}
        int l=i+a.a[i],r=i+t.a[i]-1;
        if(ended || (i && (l>pr || r<pl)))return false;
        pl=l;pr=r;
    }
    return true;
}
vector<int> subsets(int m,int L,bool up){
    vector<int> flips;
    for(int j=0;j<L;j++){
        int b=1<<j;
        if((up && !(m&b) && (!j || (m&(b>>1)))) ||
           (!up && (m&b) && (!j || !(m&(b>>1)))))
            flips.push_back(j? b|(b>>1): b);
    }
    vector<int> v(1<<flips.size());v[0]=m;
    for(int s=1;s<int(v.size());s++)
        v[s]=v[s&(s-1)]^flips[__builtin_ctz(s)];
    for(int s=1;s<int(v.size());s++)
        v[s]=(__builtin_parity(s)?1:-1)*(v[s]+1);
    v.erase(v.begin());return v;
}
inline void accum(Poly& a,const Poly& b,int s){
    if(s>0)for(int j=0;j<K;j++)a[j]+=b[j];
    else for(int j=0;j<K;j++)a[j]-=b[j];
}
struct Info{int degree; bool natural; Z slope;};
int main(int argc,char**argv){
    int w=stoi(argv[1]),L=w-1,M=1<<L;
    assert(1<=L && L<=14);
    vector<Part> lower(M),upper(M);
    vector<vector<int>> inc(M),del(M);
    for(int m=0;m<M;m++){
        auto &a=lower[m],&t=upper[m];
        for(int j=L;j;j--)if(m&(1<<(j-1))){a.a[a.len++]=j;a.n+=j;}
        t.a[0]=w;copy_n(a.a.begin(),a.len,t.a.begin()+1);
        t.len=a.len+1;t.n=a.n+w;
        inc[m]=subsets(m,L,true);del[m]=subsets(m,L,false);
    }
    Z denom=1;
    for(int j=1;j<=K;j++)denom=denom*j/gcd(int(denom%j),j);
    I bin[K][K]{};
    for(int i=0;i<K;i++){
        bin[i][0]=bin[i][i]=1;
        for(int j=1;j<i;j++)bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
    }
    auto bern=[&](const Poly&p,int d){
        vector<Z>b(d+1);
        for(int j=0;j<=d;j++)
            for(int i=j;i<=d;i++)b[i]+=Z(p[j])*bin[d-j][i-j];
        return b;
    };
    vector<uint32_t> table(size_t(M)*M);
    vector<Poly> polys(1);
    vector<Info> info{{-1,false,0}};
    unordered_multimap<uint64_t,uint32_t> dict;
    unordered_map<uint64_t,bool> elevated;
    long long total=0,natural=0,certified=0,mincount=0;
    int minT=0,minM=0,maxd=-1,badshown=0;
    Z minSlope=Z(1)<<120;
    for(int t=0;t<M;t++){
        const Part&T=upper[t];
        auto row=table.data()+size_t(t)*M;
        for(int m=M-1;m>=0;m--){
            const Part&A=lower[m];
            if(!connected(A,T))continue;
            int n=T.n-A.n;
            Poly p{};
            if(n==1)p[0]=1;
            else{
                Poly lo{},hi{};
                for(int s:inc[m]){
                    auto id=row[abs(s)-1];
                    if(id)accum(lo,polys[id],s);
                }
                for(int s:del[t]){
                    auto id=table[size_t(abs(s)-1)*M+m];
                    if(id)accum(hi,polys[id],s);
                }
                if(lo[K-1]!=hi[K-1]){
                    cout<<"degree capacity exceeded at "<<show(T)<<"/"<<show(A)<<endl;
                    return 2;
                }
                p[0]=hi[0];
                for(int j=1;j<K;j++)p[j]=hi[j]+lo[j-1]-hi[j-1];
            }
            uint64_t h=0;
            for(int j=K-1;j>=0;j--)h=h*0x9e3779b97f4a7c15ULL+uint64_t(p[j]);
            auto range=dict.equal_range(h);
            uint32_t id=0;
            for(auto it=range.first;it!=range.second;++it){
                if(polys[it->second]==p){id=it->second;break;}
            }
            if(!id){
                // Even if all 2^L terms per side have magnitude cap,
                // all accumulations and the three-term combination fit int64.
                for(I v:p)if(v>cap || v < -cap){
                    cout<<"coefficient capacity exceeded "<<show(T)<<"/"<<show(A)<<endl;
                    return 3;
                }
                int d=K-1;while(d>=0 && !p[d])--d;
                Z slope=0;
                for(int j=0;j<=d;j++)slope+=Z(p[j])*(denom/(j+1));
                auto b=bern(p,d);
                bool good=d>=0 && *min_element(b.begin(),b.end())>=0;
                id=polys.size();polys.push_back(p);info.push_back({d,good,slope});
                dict.emplace(h,id);
            }
            row[m]=id;
            auto [d,good,slope]=info[id];
            assert(d<n);
            ++total;natural+=good;maxd=max(maxd,d);
            bool cert=good;
            if(!good && d>=0){
                uint64_t key=uint64_t(id)*128+n;
                auto it=elevated.find(key);
                if(it==elevated.end()){
                    auto b=bern(p,d);
                    while(int(b.size())<n){
                        b.push_back(0);
                        for(int i=int(b.size())-1;i>0;i--){
                            Z z;
                            if(__builtin_add_overflow(b[i],b[i-1],&z)){
                                cout<<"degree elevation overflow"<<endl;return 4;
                            }
                            b[i]=z;
                        }
                    }
                    cert=*min_element(b.begin(),b.end())>=0;
                    elevated.emplace(key,cert);
                }else cert=it->second;
            }
            certified+=cert;
            if(!cert && badshown++<4){
                cout<<"needs sign analysis "<<show(T)<<"/"<<show(A)<<" A:";
                for(int j=0;j<=d;j++)cout<<" "<<p[j];
                cout<<endl;
            }
            if(slope<minSlope){minSlope=slope;minT=t;minM=m;mincount=0;}
            mincount+=(slope==minSlope);
            if(slope<0){
                cout<<"NEGATIVE SLOPE "<<show(T)<<"/"<<show(A)<<" "<<frac(slope,denom)<<endl;
                return 5;
            }
        }
    }
    cout<<"width="<<w<<" connected="<<total<<" distinct H="<<dict.size()
        <<" max degree="<<maxd<<" positive via natural degree="<<natural
        <<" positive via degree <=n-1="<<certified<<"\nminimum slope="
        <<frac(minSlope,denom)<<" multiplicity="<<mincount<<" shape="
        <<show(upper[minT])<<"/"<<show(lower[minM])<<endl;
    auto id=table[size_t(minT)*M+minM];
    auto b=bern(polys[id],info[id].degree);
    cout<<"minimizer natural Bernstein nonzeros (i,B_i):";
    for(int i=0;i<int(b.size());i++)if(b[i])cout<<" ("<<i<<","<<dec(b[i])<<")";
    cout<<endl;
    if(w==12)assert(total==1494240 && certified==total && minSlope*2028117==256*denom);
}
"""
cc = next((shutil.which(c) for c in ("c++","g++","clang++") if shutil.which(c)), None)
if cc is None:
    print("No native compiler; no additional cases counted.")
else:
    start = monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp)/"density.cpp", Path(tmp)/"density"
        cpp.write_text(src)
        build = subprocess.run([cc,"-O3","-march=native","-std=c++17",str(cpp),"-o",str(exe)],
                               capture_output=True,text=True,timeout=30)
        if build.returncode:
            print(build.stderr[:3000])
        else:
            for w in (12,13,14):
                try:
                    t0 = monotonic()
                    r = subprocess.run([str(exe),str(w)],capture_output=True,text=True,
                                       timeout=max(1,270-(t0-start)))
                    print(r.stdout,r.stderr,"exit",r.returncode,"seconds",round(monotonic()-t0,2),
                          flush=True)
                    if r.returncode:
                        break
                except subprocess.TimeoutExpired as e:
                    print(e.stdout or "", "width",w,"incomplete; not counted",flush=True)
                    break
```

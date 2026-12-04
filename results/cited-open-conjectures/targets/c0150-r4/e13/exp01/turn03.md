```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, hashlib, shutil, subprocess, zlib

# Each run is self-contained. Shard by residue, not by tree profile:
# a pair tied at q=3 must enter the same shard even across profiles.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <filesystem>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U M=(1ULL<<61)-1,N=5469566585ULL;
constexpr int B=512,K=23;
const U countS[]={0,1,14,300,6722,130812,1452935,9809476,41464285,119458625,302637885,537014838,830821035,1274970432,2351799225ULL};
const int rooted[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};
int st[15],en[15],b0,b1;
U h[2][30];
using Row=array<U,15>;
vector<Row> Q[2]; vector<int> sz; vector<vector<int>> child;
void ck(bool b,const char* s){if(!b){cerr<<s<<endl;abort();}}
inline U red(W x){
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61);return y>=M?y-M:y;
}
U pw(U x,U n){U r=1;for(;n;n>>=1,x=red(W(x)*x))if(n&1)r=red(W(r)*x);return r;}
template<class Fn> void forest(int rem,int cap,int low,int d,int* ids,Fn& f){
    if(!rem){f(d);return;}
    if(rem<=cap)for(int i=max(low,st[rem]);i<en[rem];++i){ids[d]=i;f(d+1);}
    for(int i=low;i<en[min(cap,rem/2)];++i){ids[d]=i;forest(rem-sz[i],cap,i,d+1,ids,f);}
}
int poly(int q,int* ids,int d,U* a){
    a[0]=1;int deg=0;
    for(int t=0;t<d;++t){
        int id=ids[t],s=sz[id];const U* b=Q[q][id].data();
        for(int j=deg+s;j>=0;--j){
            W x=0;for(int v=max(0,j-deg);v<=min(s,j);++v)x+=W(b[v])*a[j-v];
            a[j]=red(x);
        }
        deg+=s;
    }
    return deg;
}
U value(int q,int* ids,int d){
    U a[30];int n=poly(q,ids,d,a);W x=0;
    for(int j=0;j<=n;++j)x+=W(a[j])*h[q][j+1];return red(x);
}
void init(){
    for(int q=0;q<2;++q){
        U D=1;
        for(int j=1;j<=29;++j){
            U f=(M+1-pw(q?9:3,j))%M;
            D=red(W(D)*f);h[q][j]=pw(f,M-2);
            ck(red(W(f)*h[q][j])==1,"undefined denominator");
        }
        ck(D==(q?581955272533040274ULL:220255215141307650ULL),"bad D29");
    }
    int ids[30];
    for(int s=1;s<=14;++s){
        st[s]=sz.size();
        auto add=[&](int d){
            for(int q=0;q<2;++q){
                U a[30];ck(poly(q,ids,d,a)==s-1,"branch degree");Row r{};W x=0;
                for(int j=0;j<s;++j){x+=W(a[j])*h[q][1+j];r[j+1]=a[j]?M-a[j]:0;}
                r[0]=red(x);Q[q].push_back(r);
            }
            child.emplace_back(ids,ids+d);sz.push_back(s);
        };
        forest(s-1,s-1,0,0,ids,add);en[s]=sz.size();ck(en[s]-st[s]==rooted[s],"branch count");
    }
}
string code(const vector<int>& ids){
    vector<string> v;for(int i:ids)v.push_back(code(child[i]));sort(v.begin(),v.end());
    string s="(";for(auto& x:v)s+=x;return s+")";
}
string file(int t,int b){return "keys-"+to_string(t)+"-"+to_string(b);}
struct Sink{
    FILE* f=nullptr;vector<U> v;
    void flush(){if(!v.empty()){ck(fwrite(v.data(),8,v.size(),f)==v.size(),"short write");v.clear();}}
    void push(U x){v.push_back(x);if(v.size()==8192)flush();}
};
struct Scan{
    int tid,ids[30];U lo,hi,pos=0,done=0,kept=0,target=0;
    bool finding;array<Sink,B> out;
    vector<pair<U,string>> recovered;
    Scan(int t,U l,U u,bool find=false):tid(t),lo(l),hi(u),finding(find){}
    template<int S> void emit(int d){
        int first=max(st[S],d?ids[d-1]:0);
        U base=pos;pos+=en[S]-first;
        if(base>=hi || pos<=lo)return;
        U a[30],w[S+1];int deg=poly(0,ids,d,a);
        ck(deg==28-S,"centroid degree");
        for(int j=0;j<=S;++j){
            W x=0;for(int k=0;k<=deg;++k)x+=W(a[k])*h[0][j+k+1];w[j]=red(x);
        }
        int beg=first+int(max(base,lo)-base),end=first+int(min(pos,hi)-base);
        for(int i=beg;i<end;++i){
            W x=0;const U* v=Q[0][i].data();
            for(int j=0;j<=S;++j)x+=W(w[j])*v[j];
            U y=red(x),rank=base+(i-first);
            if(finding){
                if(y==target){
                    ids[d]=i;ck(value(0,ids,d+1)==y,"direct rescan disagrees");
                    U y9=value(1,ids,d+1);string c=code(vector<int>(ids,ids+d+1));
                    cout<<"HIT rank="<<rank<<" q3="<<y<<" q9="<<y9<<" code="<<c<<endl;
                    recovered.emplace_back(y9,c);
                }
            }else{
                int b=int(y>>52);
                if(b>=b0 && b<b1){out[b].push(((y&((1ULL<<52)-1))<<10)|(rank>>K));++kept;}
            }
        }
        done+=end-beg;
    }
    template<int S> void group(){
        U base=pos;
        if(pos+countS[S]<=lo)pos+=countS[S];
        else if(pos<hi){
            auto f=[&](int d){emit<S>(d);};
            forest(28-S,S,0,0,ids,f);
            ck(pos==base+countS[S],"wrong centroid class count");
        }
        if constexpr(S<14){if(pos<hi)group<S+1>();}
    }
    void run(){
        if(!finding)for(int b=b0;b<b1;++b){
            out[b].f=fopen(file(tid,b).c_str(),"wb");ck(out[b].f,"open output");
            out[b].v.reserve(8192);
        }
        group<1>();ck(done==hi-lo,"missed rank interval");
        if(!finding)for(int b=b0;b<b1;++b){out[b].flush();ck(!fclose(out[b].f),"close output");}
    }
};
int main(int argc,char** argv){
    ck(argc==3,"pass bucket begin,end");b0=atoi(argv[1]);b1=atoi(argv[2]);
    ck(0<=b0 && b0<b1 && b1<=B,"bad bucket range");init();
    auto t0=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    Scan a(0,0,N/2),b(1,N/2,N);thread t([&](){a.run();});b.run();t.join();
    cout<<"visited "<<a.done+b.done<<" retained "<<a.kept+b.kept<<" seconds "<<sec()<<endl;
    map<U,set<U>> hits;U total=0;
    for(int bucket=b0;bucket<b1;++bucket){
        vector<U> keys;
        for(int tid=0;tid<2;++tid){
            string p=file(tid,bucket);auto bytes=filesystem::file_size(p);
            ck(bytes%8==0,"file alignment");size_t n=bytes/8,off=keys.size();
            keys.resize(off+n);FILE* f=fopen(p.c_str(),"rb");ck(f,"open input");
            if(n)ck(fread(keys.data()+off,8,n,f)==n,"short read");
            ck(!fclose(f),"close input");ck(filesystem::remove(p),"remove key file");
        }
        total+=keys.size();constexpr int G=2048;array<size_t,G+1> idx{};vector<U> tmp(keys.size());
        for(U x:keys)++idx[1+(x>>51)];for(int j=1;j<=G;++j)idx[j]+=idx[j-1];
        auto dest=idx;for(U x:keys)tmp[dest[x>>51]++]=x;
        vector<U> tab;
        for(int j=0;j<G;++j){
            size_t cap=1;while(cap<2*(idx[j+1]-idx[j]))cap*=2;
            tab.assign(cap,UINT64_MAX);
            for(size_t i=idx[j];i<idx[j+1];++i){
                U x=tmp[i],v=x>>10;size_t p=v&(cap-1);
                while(tab[p]!=UINT64_MAX && (tab[p]>>10)!=v)p=(p+1)&(cap-1);
                if(tab[p]!=UINT64_MAX){
                    auto& s=hits[(U(bucket)<<52)|v];s.insert(x&1023);s.insert(tab[p]&1023);
                }else tab[p]=x;
            }
        }
    }
    ck(total==a.kept+b.kept,"incomplete pooling");
    U pairs=0,survivors=0;
    for(auto& [v,chunks]:hits){
        vector<pair<U,string>> all;
        for(U chunk:chunks){
            Scan s(0,chunk<<K,min(N,(chunk+1)<<K),true);s.target=v;s.run();
            all.insert(all.end(),s.recovered.begin(),s.recovered.end());
        }
        ck(all.size()>=2,"missing reconstructed tie");
        for(size_t i=0;i<all.size();++i)for(size_t j=0;j<i;++j){
            ck(all[i].second!=all[j].second,"duplicate tree code");++pairs;
            if(all[i].first==all[j].first){++survivors;cout<<"SURVIVOR "<<all[i].second<<" "<<all[j].second<<endl;}
        }
    }
    cout<<"BUCKETS ["<<b0<<","<<b1<<") COUNT "<<total<<" TIED_VALUES "<<hits.size()
        <<" TIED_PAIRS "<<pairs<<" SURVIVORS "<<survivors<<" SECONDS "<<sec()<<endl;
}
'''
payload = zlib.compress(src.encode(), 9)
print("Reusable engine SHA256:", hashlib.sha256(payload).hexdigest(), flush=True)
print("ENGINE85", base64.b85encode(payload).decode(), flush=True)
with TemporaryDirectory(prefix="ps29-shard-", dir=".") as name:
    w = Path(name).resolve()
    assert shutil.disk_usage(w).free > 10 * 2**30
    (w/"engine.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-pthread",
                    str(w/"engine.cpp"),"-o",str(w/"engine")],check=True)
    subprocess.run([str(w/"engine"),"0","64"],cwd=w,check=True)
```

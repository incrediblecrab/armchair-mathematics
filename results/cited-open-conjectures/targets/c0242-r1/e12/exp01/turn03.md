```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction

work = Path(tempfile.mkdtemp(prefix="degree8256_"))
print("WORK", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using Bits=bitset<8300>;
using Word=vector<int>;
using Clock=chrono::steady_clock;
constexpr U unit=0x0001000100010001ULL;
int p;
U add4(U a,U b){
    U z=a+b;
    return z-(((z+(32768-p)*unit)&(unit<<15))>>15)*p;
}
U neg4(U x){
    U out=0;
    for(int s=0;s<4;s++){U t=(x>>(16*s))&65535; if(t)out|=(p-t)<<(16*s);}
    return out;
}
vector<U> sums(const vector<U>& c,int i,int j){
    vector<U> v(size_t(1)<<(j-i));
    for(int k=i;k<j;k++){
        size_t h=size_t(1)<<(k-i);
        for(size_t t=0;t<h;t++)v[t+h]=add4(v[t],c[k]);
    }
    return v;
}
U hashkey(U x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
struct Table{
    vector<U> keys; vector<I> ids; size_t mask;
    void reset(size_t n){
        size_t h=2;while(h < 2*n)h*=2;
        keys.assign(h,~U(0));ids.resize(h);mask=h-1;
    }
    void put(U k,I x){
        size_t j=hashkey(k)&mask;
        while(keys[j]!=~U(0))j=(j+1)&mask;
        keys[j]=k;ids[j]=x;
    }
    template<class F> void get(U k,F f)const{
        size_t j=hashkey(k)&mask;
        for(;keys[j]!=~U(0);j=(j+1)&mask)if(keys[j]==k)f(ids[j]);
    }
};
struct Half{
    int a; vector<U> v,w;vector<I> id,start;
    Half(const vector<U>& c,int i,int j){
        a=(j-i)/2;
        v=sums(c,i,i+a);auto tmp=sums(c,i+a,j);
        start.assign(p+1,0);
        for(U k:tmp)start[(k&65535)+1]++;
        partial_sum(start.begin(),start.end(),start.begin());
        auto ptr=start;w.resize(tmp.size());id.resize(tmp.size());
        for(I x=0;x<tmp.size();x++){
            I t=ptr[tmp[x]&65535]++;w[t]=tmp[x];id[t]=x;
        }
    }
    I need(int b,U x)const{
        int u=b-int(x&65535);return u<0?u+p:u;
    }
    size_t count(int b)const{
        size_t n=0;for(U x:v){I u=need(b,x);n+=start[u+1]-start[u];}return n;
    }
    template<class F> void each(int b,F f)const{
        for(I i=0;i<v.size();i++){
            U x=v[i];I u=need(b,x);
            for(I j=start[u];j<start[u+1];j++)f(add4(x,w[j]),i|(id[j]<<a));
        }
    }
};
bool prime(int x){for(int i=2;i*i<=x;i++)if(x%i==0)return false;return true;}
struct Test{int p;Bits mask;};
int main(int argc,char**argv){
    assert(argc==4);
    int n=atoi(argv[1]),resume=atoi(argv[2]),stop=atoi(argv[3]),m=n-3;
    assert(8256<=n&&n<=8261);
    vector<int> root(n+1);iota(root.begin(),root.end(),0);
    auto find=[&](int i){while(i!=root[i])i=root[i];return i;};
    auto tie=[&](int i,int j){i=find(i);j=find(j);root[max(i,j)]=min(i,j);};
    for(int q:{4127,4129})if(m<=2*q&&2*q<=n)
        for(int i=0;i<=n-2*q;i++){tie(i,i+q);tie(i,i+2*q);}
    if(m<=8259&&8259<=n)for(int i=0;i<=n-8259;i++){
        tie(i,i+8259);tie(i+2753,i+5506);
    }
    for(int& i:root)i=find(i);
    Bits known;
    for(int k=0;k<=n;k++)
        if(k<=n-8147||k>=8147||(k>=4111&&k<=n-4111))known.set(root[k]);
    vector<Test> tests;
    for(int q=8146;q>3000;q--){
        if(!prime(q)||q==4111||q==4127||q==4129)continue;
        int a=m/q,r=m%q;if(a>2||r+3>=q)continue;
        Bits b;
        for(int j=0;j<=a;j++)for(int t=0;t<=r+3;t++)b.set(root[j*q+t]);
        tests.push_back({q,b});
    }
    bool running=resume==4111;
    vector<Word> parents(1);
    while(!tests.empty()){
        int best=0;
        for(int i=1;i<(int)tests.size();i++)
            if((tests[i].mask&~known).count()<(tests[best].mask&~known).count())best=i;
        Test t=tests[best];tests.erase(tests.begin()+best);
        p=t.p;Bits fresh=t.mask&~known;known|=t.mask;
        // A restart is permitted only at a separately verified unique all-zero branch.
        if(!running){if(p==resume)running=true;continue;}
        auto begin=Clock::now();
        int a=m/p,r=m%p;
        vector<int> inv(r+2),c(r+1);
        inv[1]=c[0]=1;
        for(int i=2;i<=r;i++)inv[i]=p-(p/i)*inv[p%i]%p;
        for(int i=1;i<=r;i++)c[i]=(p-c[i-1])*(r-i+1)%p*inv[i]%p;
        vector<array<int,4>> A(n+1);
        for(int j=0;j<=a;j++){
            int b=(j==1?p-a:1);
            for(int i=0;i<=r;i++)for(int s=0;s<4;s++)
                A[root[j*p+i+s]][s]+=b*c[i]%p;
        }
        vector<U> col(n+1),v,targets;Word idx;
        for(int k=0;k<=n;k++){
            for(int s=0;s<4;s++)col[k]|=U(A[k][s]%p)<<(16*s);
            if(fresh[k]){idx.push_back(k);v.push_back(col[k]);}
        }
        int d=v.size(),h=(d+1)/2;assert(d<=62);
        for(int i=h;i<d;i++)v[i]=neg4(v[i]);
        for(const auto& z:parents){
            U sum=0;for(int k:z)sum=add4(sum,col[k]);targets.push_back(neg4(sum));
        }
        vector<Word> out;
        auto hit=[&](size_t j,I x,I y){
            U b=U(x)|(U(y)<<h);
            Word z=parents[j];U check=0;
            while(b){int k=idx[__builtin_ctzll(b)];b&=b-1;z.push_back(k);check=add4(check,col[k]);}
            assert(check==targets[j]);out.push_back(move(z));
        };
        Table table;
        if(d<=40){
            auto left=sums(v,0,h),right=sums(v,h,d);table.reset(left.size());
            for(I x=0;x<left.size();x++)table.put(left[x],x);
            for(size_t j=0;j<parents.size();j++)for(I y=0;y<right.size();y++)
                table.get(add4(targets[j],right[y]),[&](I x){hit(j,x,y);});
        }else{
            Half L(v,0,h),R(v,h,d);
            for(int g=0;g<p;g++){
                size_t cnt=L.count(g);if(!cnt)continue;
                table.reset(cnt);
                L.each(g,[&](U k,I x){table.put(k,x);});
                for(size_t j=0;j<parents.size();j++){
                    U t0=targets[j];int u=g-int(t0&65535);if(u<0)u+=p;
                    R.each(u,[&](U k,I y){table.get(add4(k,t0),[&](I x){hit(j,x,y);});});
                }
            }
        }
        parents.swap(out);
        bool solezero=parents.size()==1&&parents[0].empty();
        if(d>=38||!solezero||p==3137||p==stop)
            cout<<"JOIN "<<n<<" "<<p<<" free="<<d<<" count="<<parents.size()
                <<" solezero="<<solezero<<" ms="
                <<chrono::duration_cast<chrono::milliseconds>(Clock::now()-begin).count()<<endl;
        if(p==3137){
            int N=(n%2?n:n-1);Bits center;
            for(int k=3137;k<=N-3137;k++)center.set(root[k]);
            assert((center&~known).none());
            size_t old=parents.size();
            parents.erase(remove_if(parents.begin(),parents.end(),[&](const Word& z){
                size_t ones=0;for(int k:z)ones+=center[k];
                return ones==0||ones==center.count();
            }),parents.end());
            cout<<"CLOSURE "<<n<<" removed="<<old-parents.size()<<" remaining="<<parents.size()<<endl;
        }
        if(parents.empty()){cout<<"EXCLUDED "<<n<<endl;return 0;}
        if(p==stop)return 0;
    }
    assert(running);
    cout<<"UNRESOLVED "<<n<<" count="<<parents.size()<<endl;
}
'''
cpp = work / "join.cpp"
exe = work / "join"
cpp.write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler for the bucketed join"
subprocess.run([cc,"-std=c++17","-O3","-march=native",str(cpp),"-o",str(exe)],check=True)
for n in range(8256,8262):
    N=n if n%2 else n-1
    T=3136
    q=Fraction(T,N-T+1)
    B=q/(1-q*q)+2*q*(1+q*q)/((N-2*T)*(1-q*q)**2)
    assert B<1
    print("B",n,N,B,flush=True)
start=time.monotonic()
for n in range(8256,8262):
    budget=260-(time.monotonic()-start)
    if budget<5: break
    try:
        subprocess.run([str(exe),str(n),"4111","3989"],check=True,timeout=budget)
    except subprocess.TimeoutExpired:
        print("TIME BUDGET",n,flush=True)
        break
```

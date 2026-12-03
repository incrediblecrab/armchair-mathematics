```python
import math
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="degree8256_full_"))
print("WORK", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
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
constexpr U ONE=0x0001000100010001ULL;
int p;
U add(U x,U y){
    U z=x+y;
    return z-(((z+(32768-p)*ONE)&(ONE<<15))>>15)*p;
}
U neg(U x){return add(p*ONE-x,0);}
vector<U> sums(const vector<U>& v,int a,int b){
    vector<U> S(size_t(1)<<(b-a));
    for(int k=a;k<b;k++){
        size_t h=size_t(1)<<(k-a);
        for(size_t i=0;i<h;i++)S[h+i]=add(S[i],v[k]);
    }
    return S;
}
U hash64(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
struct Table{
    vector<U> key;vector<I> id;size_t mask;
    void reset(size_t n){
        size_t h=2;while(h<2*n)h*=2;
        key.assign(h,~U(0));id.resize(h);mask=h-1;
    }
    void put(U k,I x){
        size_t j=hash64(k)&mask;
        while(key[j]!=~U(0))j=(j+1)&mask;
        key[j]=k;id[j]=x;
    }
    template<class F> void get(U k,F f)const{
        size_t j=hash64(k)&mask;
        while(key[j]!=~U(0)){
            if(key[j]==k)f(id[j]);
            j=(j+1)&mask;
        }
    }
};
// Enumerate half-assignments having one prescribed first residue.
// The cut can be unbalanced when the other side includes many distinct parents.
struct Half{
    int cut;vector<U> head,tail;vector<I> ids,start;
    Half(const vector<U>& v,int a,int b,int c):cut(c){
        head=sums(v,a,a+c);auto tmp=sums(v,a+c,b);
        start.assign(p+1,0);
        for(U x:tmp)start[(x&65535)+1]++;
        partial_sum(start.begin(),start.end(),start.begin());
        auto ptr=start;tail.resize(tmp.size());ids.resize(tmp.size());
        for(I j=0;j<tmp.size();j++){
            I i=ptr[tmp[j]&65535]++;tail[i]=tmp[j];ids[i]=j;
        }
    }
    int need(int g,U x)const{
        int u=g-int(x&65535);return u<0?u+p:u;
    }
    size_t count(int g)const{
        size_t n=0;for(U x:head){int u=need(g,x);n+=start[u+1]-start[u];}
        return n;
    }
    template<class F> void each(int g,F f)const{
        for(I i=0;i<head.size();i++){
            U x=head[i];int u=need(g,x);
            for(I j=start[u];j<start[u+1];j++)f(add(x,tail[j]),i|(ids[j]<<cut));
        }
    }
};
bool prime(int x){for(int i=2;i*i<=x;i++)if(x%i==0)return false;return true;}
struct Test{int q;Bits support;};
int main(int argc,char** argv){
    assert(argc==3);
    int n=atoi(argv[1]),resume=atoi(argv[2]),m=n-3;
    assert(8256<=n&&n<=8261);
    vector<int> root(n+1);iota(root.begin(),root.end(),0);
    auto find=[&](int i){while(i!=root[i])i=root[i];return i;};
    auto tie=[&](int i,int j){i=find(i);j=find(j);root[max(i,j)]=min(i,j);};
    for(int q:{4127,4129})if(m<=2*q&&2*q<=n)
        for(int i=0;i<=n-2*q;i++){tie(i,i+q);tie(i,i+2*q);}
    if(m<=8259&&8259<=n)for(int i=0;i<=n-8259;i++){
        tie(i,i+8259);tie(i+2753,i+5506);
    }
    for(int k=0;k<=n;k++)root[k]=find(k);
    Bits known;
    for(int k=0;k<=n;k++)
        if(k<=n-8147||k>=8147||(k>=4111&&k<=n-4111))known.set(root[k]);
    vector<Test> tests;
    for(int q=8146;q>3000;q--){
        int a=m/q,r=m%q;
        if(!prime(q)||q==4111||q==4127||q==4129||a>2||r+3>=q)continue;
        Bits b;
        for(int j=0;j<=a;j++)for(int t=0;t<=r+3;t++)b.set(root[j*q+t]);
        tests.push_back({q,b});
    }
    vector<Word> parents(1);
    bool running=resume==4111,closed=false;
    while(!tests.empty()){
        int best=0;
        for(int i=1;i<(int)tests.size();i++)
            if((tests[i].support&~known).count()<(tests[best].support&~known).count())best=i;
        Test t=tests[best];tests.erase(tests.begin()+best);
        p=t.q;Bits fresh=t.support&~known;known|=t.support;
        if(!running){if(p==resume)running=true;continue;}
        int a=m/p,r=m%p;
        vector<int> inv(r+2),c(r+1);inv[1]=c[0]=1;
        for(int i=2;i<=r;i++)inv[i]=p-(p/i)*inv[p%i]%p;
        for(int i=1;i<=r;i++)c[i]=(p-c[i-1])*(r-i+1)%p*inv[i]%p;
        vector<array<int,4>> A(n+1);
        for(int j=0;j<=a;j++)for(int i=0;i<=r;i++)for(int s=0;s<4;s++)
            A[root[j*p+i+s]][s]+=(j==1?p-a:1)*c[i]%p;
        vector<U> col(n+1),v,targets;Word idx;
        for(int k=0;k<=n;k++){
            for(int s=0;s<4;s++)col[k]|=U(A[k][s]%p)<<(16*s);
            if(fresh[k]){idx.push_back(k);v.push_back(col[k]);}
        }
        for(const auto& z:parents){
            U sum=0;for(int k:z)sum=add(sum,col[k]);targets.push_back(neg(sum));
        }
        int d=v.size(),lg=0;
        while((size_t(1)<<lg)<parents.size())lg++;
        int h=min(d,(d+lg+1)/2),b=d-h;
        assert(d<=62&&h<32&&b<32);
        for(int i=h;i<d;i++)v[i]=neg(v[i]);
        vector<Word> out;
        auto hit=[&](size_t j,I x,I y){
            U bits=U(x)|(U(y)<<h),check=0;Word z=parents[j];
            while(bits){
                int k=idx[__builtin_ctzll(bits)];bits&=bits-1;
                z.push_back(k);check=add(check,col[k]);
            }
            assert(check==targets[j]);out.push_back(move(z));
        };
        Table table;
        if(max(h,b)<=20){
            auto L=sums(v,0,h),R=sums(v,h,d);table.reset(L.size());
            for(I x=0;x<L.size();x++)table.put(L[x],x);
            for(size_t j=0;j<parents.size();j++)for(I y=0;y<R.size();y++)
                table.get(add(targets[j],R[y]),[&](I x){hit(j,x,y);});
        }else{
            Half L(v,0,h,h/2),R(v,h,d,max(0,(b-lg)/2));
            for(int g=0;g<p;g++){
                size_t cnt=L.count(g);if(!cnt)continue;
                table.reset(cnt);
                L.each(g,[&](U k,I x){table.put(k,x);});
                for(size_t j=0;j<parents.size();j++){
                    U t0=targets[j];int u=g-int(t0&65535);if(u<0)u+=p;
                    R.each(u,[&](U k,I y){table.get(add(k,t0),[&](I x){hit(j,x,y);});});
                }
            }
        }
        size_t prev=parents.size();parents.swap(out);
        int zeros=count_if(parents.begin(),parents.end(),[](const Word& z){return z.empty();});
        assert(zeros==(closed?0:1));
        if(d>=38||prev!=1||parents.size()!=1||p==3137)
            cout<<"JOIN "<<n<<" "<<p<<" free="<<d<<" "<<prev<<"->"<<parents.size()
                <<" solezero="<<(parents.size()==1&&zeros==1)<<endl;
        if(p==3989){
            int reference[]={92,49,98,86,72,58};
            assert(parents.size()==size_t(reference[n-8256]));
        }
        if(p==3137){
            int N=(n%2?n:n-1);Bits center;
            for(int k=3137;k<=N-3137;k++)center.set(root[k]);
            assert((center&~known).none());
            size_t old=parents.size();
            parents.erase(remove_if(parents.begin(),parents.end(),[&](const Word& z){
                size_t ones=0;for(int k:z)ones+=center[k];
                return ones==0||ones==center.count();
            }),parents.end());
            closed=true;
            cout<<"CLOSURE "<<n<<" removed="<<old-parents.size()<<" remaining="<<parents.size()<<endl;
        }
        if(parents.empty()){assert(closed);cout<<"EXCLUDED "<<n<<endl;return 0;}
    }
    cout<<"UNRESOLVED "<<n<<" parents="<<parents.size()<<endl;
    return running?0:2;
}
'''
cpp, exe = work / "full.cpp", work / "full"
cpp.write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc, "-std=c++17", "-O3", "-march=native", str(cpp), "-o", str(exe)], check=True)
deadline = time.monotonic() + 273
for n in range(8256, 8262):
    N, T = n - (n % 2 == 0), 3136
    q = Fraction(T, N-T+1)
    B = q/(1-q*q) + 2*q*(1+q*q)/((N-2*T)*(1-q*q)**2)
    assert B < 1
    budget = deadline - time.monotonic()
    if budget < 8:
        print("NOT STARTED", n, flush=True)
        break
    print("RUN", n, "B", B, flush=True)
    try:
        subprocess.run([str(exe), str(n), "4111"], check=True, timeout=budget)
    except subprocess.TimeoutExpired:
        print("TIME BUDGET", n, flush=True)
        break
```

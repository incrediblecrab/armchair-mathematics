```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

# The lower endpoints below are the proved zero-edge lengths from turn 8.
# Work on the same 36 dimensions, starting with the highest-ranked ones.
# Before a large join, sieve its matches with a bitset of the residues
# attainable in the following short gap. This is a necessary test only.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <memory>
#include <vector>
using namespace std;
using U=uint32_t;
using Clock=chrono::steady_clock;
using Check=int(*)(int,const int*,const int*);
struct M{
    U p,pp,bias;
    M(int k=3):p(k),pp(65537u*k),bias(0x80008000u-pp){}
    U add(U x,U y)const{U t=x+y;return t-(((t+bias)&0x80008000u)>>15)*p;}
    U sub(U x,U y)const{return add(x,pp-y);}
    int ix(U x)const{return (x>>16)*p+(x&65535u);}
};
struct Row{M p;int a,h;vector<U> v;vector<uint64_t> reachable;};
struct V{U x=0,y=0;};
struct Table{
    M p,q;int a,s,h,nr;bool direct;
    vector<V> L0,L1,R0,R1,fast;
    vector<int> head,link;
    unsigned slot(U x)const{
        if(direct)return p.ix(x);
        x^=x>>16;x*=0x7feb352dU;x^=x>>15;
        return x&(head.size()-1);
    }
    vector<V> make(int lo,int hi,const Row&r,const Row*t){
        int N=1;for(int k=lo;k<hi;k++)N*=3;
        vector<V> v(N);int z=1;
        for(int k=lo;k<hi;k++){
            U x=r.v[k],y=t?t->v[k]:0;
            for(int i=0;i<z;i++){
                V a=v[i];v[i+z]={p.add(a.x,x),q.add(a.y,y)};
                v[i+2*z]={p.sub(a.x,x),q.sub(a.y,y)};
            }
            z*=3;
        }
        return v;
    }
    Table(const Row&r,const Row*t,int start,bool whole):p(r.p),q(t?t->p:M()),a(start),h(r.h){
        s=whole?a:a+(h+2-a)/2;
        int b=a+(s-a)/2,c=s+(h+1-s)/2;
        L0=make(a,b,r,t);L1=make(b,s,r,t);R0=make(s,c,r,t);R1=make(c,h+1,r,t);
        nr=R0.size();int N=nr*int(R1.size());size_t z=1;while(z<2ull*N)z*=2;
        direct=N>2000000 && p.p*p.p<3*z;
        head.assign(direct?p.p*p.p:z,-1);link.resize(N);
        if(!direct&&N<=2000000)fast.resize(N);
        int i=0;for(auto b:R1)for(auto a:R0){
            U x=p.add(a.x,b.x);
            if(!fast.empty())fast[i]={x,q.add(a.y,b.y)};
            auto k=slot(x);link[i]=head[k];head[k]=i++;
        }
    }
    V get(int i)const{
        if(!fast.empty())return fast[i];
        auto a=R0[i%nr],b=R1[i/nr];return {p.add(a.x,b.x),q.add(a.y,b.y)};
    }
};
struct Pick{int a,s,l,r;};
struct S{
    int n,m,first;Check check;vector<Row> rows;vector<unique_ptr<Table>> cache;
    vector<Pick> path;
    Clock::time_point deadline;
    long long ops=0,hits=0,leaves=0,filtered=0;
    S(int N,Check cb):n(N),m((n-1)/2),check(cb){
        int a=0;
        auto add=[&](int p,int h,int N0){
            if(h<a)return;
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            Row r{M(p),a,h,{},{}};
            long long w=1;
            for(int k=0;k<=h;k++){
                int x=((2*k-n)%p+p)%p,y=w*((n&1)?1:x)%p;
                r.v.push_back(U(y)|(U((long long)y*x%p*x%p)<<16));
                w=(-w*(N0-k)%p*inv[k+1]%p+p)%p;
            }
            rows.push_back(move(r));a=h+1;
        };
        for(int p=n;p>n/2;p--){
            bool is=p>=2;for(int k=2;k*k<=p;k++)if(p%k==0){is=false;break;}
            if(is&&n-p<=m)add(p,n-p,n-p);
        }
        add(12289,m,n);cache.resize(rows.size());
    }
    template<class F> void digits(F f){
        for(auto t:path){
            auto part=[&](int k,int code){for(;code;code/=3,k++)if(code%3)f(k,code%3==1?1:-1);};
            part(t.a,t.l);part(t.s,t.r);
        }
    }
    void prep(Row&r){
        if(!r.reachable.empty())return;
        int N=1;for(int k=r.a;k<=r.h;k++)N*=3;
        vector<U> v(N);int z=1;
        for(int k=r.a;k<=r.h;k++){
            U x=r.v[k];for(int i=0;i<z;i++){v[i+z]=r.p.add(v[i],x);v[i+2*z]=r.p.sub(v[i],x);}
            z*=3;
        }
        r.reachable.assign((r.p.p*r.p.p+63)/64,0);
        for(U t:v){int b=r.p.ix(t);r.reachable[b>>6]|=uint64_t(1)<<(b&63);}
    }
    int walk(int i,U target,Table* supplied=nullptr){
        if(i==int(rows.size())){
            leaves++;vector<int>x,y;digits([&](int k,int d){x.push_back(k);y.push_back(d);});
            return check(x.size(),x.data(),y.data())?1:0;
        }
        if((++ops&8191)==0&&Clock::now()>=deadline)return 2;
        Table*t=supplied?supplied:cache[i].get();
        auto&r=rows[i];Row*next=i+1<int(rows.size())?&rows[i+1]:nullptr;
        if(!t){
            if(Clock::now()>=deadline)return 2;
            if(r.h+1-r.a>32)return 2;
            cache[i]=make_unique<Table>(r,next,r.a,r.h+1-r.a<=14);t=cache[i].get();
        }
        bool sieve=(r.h+1-t->a>=23 && next&&next->h+1-next->a<=13);
        if(sieve)prep(*next);
        bool got=false;U base=0;int li=0;
        for(auto b:t->L1)for(auto a:t->L0){
            if((++ops&65535)==0&&Clock::now()>=deadline)return 2;
            U need=t->p.sub(target,t->p.add(a.x,b.x)),ab=t->q.add(a.y,b.y);
            for(int ri=t->head[t->slot(need)];ri>=0;ri=t->link[ri]){
                V c=t->get(ri);if(!t->direct&&c.x!=need)continue;
                if(i==first){
                    int code=li?li:ri;if(!code)continue;
                    while(code%3==0)code/=3;if(code%3!=1)continue;
                }
                if(!got){
                    if(next)digits([&](int k,int d){base=d==1?next->p.sub(base,next->v[k]):
                                                                next->p.add(base,next->v[k]);});
                    got=true;
                }
                U nt=t->q.sub(base,t->q.add(ab,c.y));hits++;
                if(sieve){int k=t->q.ix(nt);if(!(next->reachable[k>>6]>>(k&63)&1)){filtered++;continue;}}
                path.push_back({t->a,t->s,li,ri});
                int z=walk(i+1,nt);path.pop_back();if(z)return z;
            }
            li++;
        }
        return 0;
    }
    void run(int lower,int width,int total,int per,int*st,long long*out){
        vector<array<int,3>> jobs;
        for(int i=0;i<int(rows.size());i++){
            int a=max(lower,rows[i].a),g=rows[i].h+1-a;
            if(g>0&&g<=width)jobs.push_back({g,i,a});
        }
        sort(jobs.begin(),jobs.end());
        auto stop=Clock::now()+chrono::milliseconds(total);
        for(auto [g,i,a]:jobs){
            if(Clock::now()>=stop)break;
            first=i;deadline=min(stop,Clock::now()+chrono::milliseconds(per));
            Table top(rows[i],i+1<int(rows.size())?&rows[i+1]:nullptr,a,false);
            int z=walk(i,0,&top);
            for(int k=a;k<=rows[i].h;k++)st[k]=z;
            // Keep small reusable tables, not large one-off continuations.
            for(int t=i+1;t<int(rows.size());t++){
                if(cache[t]&&cache[t]->link.size()>60000)cache[t].reset();
                vector<uint64_t>().swap(rows[t].reachable);
            }
            if(z==1)break;
        }
        out[0]=ops;out[1]=hits;out[2]=filtered;out[3]=leaves;
    }
};
extern "C" void run(int n,int lower,int width,int total,int per,Check cb,int*st,long long*out){
    S s(n,cb);s.run(lower,width,total,per,st,out);
}
'''
CB=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"gaps.cpp";so=Path(td)/"gaps.so";path.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],check=True)
    lib=CDLL(str(so));lib.run.argtypes=[c_int]*5+[CB,POINTER(c_int),POINTER(c_longlong)]
    lib.run.restype=None
    def job(n,lo,total,per):
        m=(n-1)//2;w=[1]
        for k in range(m):w.append(-w[-1]*(n-k)//(k+1))
        js=((n+1)%2,(n+1)%2+2);found=[]
        @CB
        def exact(length,x,y):
            v=[(x[i],y[i]) for i in range(length)]
            if all(sum(w[k]*(2*k-n)**j*d for k,d in v)==0 for j in js):
                found.append(v);return 1
            return 0
        st=(c_int*(m+1))(*([2]*(m+1)));counts=(c_longlong*4)()
        t=monotonic();lib.run(n,lo,32,total,per,exact,st,counts)
        pending=[]
        for k in range(lo,m+1):
            if st[k]!=2:continue
            if pending and pending[-1][1]==k-1:pending[-1][1]=k
            else:pending.append([k,k])
        print(n,"lower",lo,"proved-empty first-D",list(st).count(0),"unresolved",pending,
              "ops/hits/filtered/leaves",list(counts),"seconds",round(monotonic()-t,2),
              "two-moment witnesses",found,flush=True)
        return pending,found
    for n in (15,18,19):
        u,w=job(n,0,1500,1000);j=(n+1)%2
        ok=any(any(v) and all(sum((-1)**k*comb(n,k)*(2*k-n)**e*d for k,d in enumerate(v))==0
                             for e in (j,j+2)) for v in product((-1,0,1),repeat=(n+1)//2))
        assert bool(w)==ok and (ok or not u)
    stop=monotonic()+274
    for n,lo in [(8205,60),(8213,68),(8200,55),(8199,54),(8202,57),(8212,67),
                 (8201,56),(8204,59),(8198,53),(8203,58),(8215,70),(8195,50),
                 (8214,69),(8216,71),(8241,33),(8240,32),(8250,42),(8249,41)]:
        budget=min(41000,int(1000*(stop-monotonic())))
        if budget<2500:break
        job(n,lo,budget,24000)
```

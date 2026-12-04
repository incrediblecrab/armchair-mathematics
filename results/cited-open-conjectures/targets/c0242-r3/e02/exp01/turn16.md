```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from time import monotonic

# Finish the four outstanding first-D intervals at n=8267. A whole
# 12- or 14-digit continuation is indexed once, rather than doing a
# fresh half-join for each of millions of incoming residues.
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
struct M {
    U p,pp,bias;
    M(int k=3):p(k),pp(65537u*k),bias(0x80008000u-pp){}
    inline U add(U x,U y)const{U t=x+y;return t-(((t+bias)&0x80008000u)>>15)*p;}
    inline U sub(U x,U y)const{return add(x,pp-y);}
};
struct Row {M p;int a,h;vector<U> c;};
struct V {U x,y;};
struct B {
    M p,q;int a,s,h,nr; bool direct;
    vector<V> L,A,Bb,fast;
    vector<int> head,link;
    inline unsigned slot(U x)const{
        if(direct)return (x>>16)*p.p+(x&65535u);
        x^=x>>16;x*=0x7feb352du;x^=x>>15;
        return x&(head.size()-1);
    }
    vector<V> make(int lo,int hi,const Row&r,const Row*t){
        int N=1;for(int k=lo;k<hi;k++)N*=3;
        vector<V> v(N);int z=1;
        for(int k=lo;k<hi;k++){
            U x=r.c[k],y=t?t->c[k]:0;
            for(int i=0;i<z;i++){
                V a=v[i];v[i+z]={p.add(a.x,x),q.add(a.y,y)};
                v[i+2*z]={p.sub(a.x,x),q.sub(a.y,y)};
            }
            z*=3;
        }
        return v;
    }
    // To avoid a full left array on the widest joins, construct the left
    // side as two short arrays in the traversal. Their sizes multiply to 3^(s-a).
    vector<V> Lhi;
    B(const Row&r,const Row*t,int first,bool whole):p(r.p),q(t?t->p:M(3)),a(first),h(r.h){
        int g=h+1-a;s=whole?a:a+(g+1)/2;
        int e=a+(s-a)/2,f=s+(h+1-s)/2;
        L=make(a,e,r,t);Lhi=make(e,s,r,t);A=make(s,f,r,t);Bb=make(f,h+1,r,t);
        nr=A.size();int N=nr*int(Bb.size());
        size_t z=1;while(z<2ull*N)z*=2;
        direct=N>2000000 && p.p*p.p<3*z;
        head.assign(direct?p.p*p.p:z,-1);
        link.resize(N);
        if(!direct && N<=5000000)fast.resize(N);
        int i=0;
        for(auto b:Bb)for(auto a:A){
            U x=p.add(a.x,b.x);
            if(!fast.empty())fast[i]={x,q.add(a.y,b.y)};
            auto k=slot(x);link[i]=head[k];head[k]=i++;
        }
    }
    inline V get(int i)const{
        if(!fast.empty())return fast[i];
        auto a=A[i%nr],b=Bb[i/nr];return {p.add(a.x,b.x),q.add(a.y,b.y)};
    }
};
struct Pick {int a,s,l,r;};
struct Engine {
    int n,m;Check ck;vector<Row> rows;vector<unique_ptr<B>> cache;vector<Pick> path;
    Clock::time_point deadline;
    long long ops=0,hits=0,leaves=0;
    int first,ansFirst=-1;
    Engine(int N,Check cb):n(N),m((n-1)/2),ck(cb){
        int a=0;
        auto add=[&](int p,int h,int N0){
            if(h<a)return;
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            Row r{M(p),a,h,{}};
            long long w=1;
            for(int k=0;k<=h;k++){
                int x=((2*k-n)%p+p)%p,y=w*((n&1)?1:x)%p;
                r.c.push_back(U(y)|(U((long long)y*x%p*x%p)<<16));
                w=(-w*(N0-k)%p*inv[k+1]%p+p)%p;
            }
            rows.push_back(move(r));a=h+1;
        };
        for(int p=n;p>n/2;p--){
            bool is=p>=2;for(int j=2;j*j<=p;j++)if(p%j==0){is=false;break;}
            if(is&&n-p<=m)add(p,n-p,n-p);
        }
        add(12289,m,n);cache.resize(rows.size());
    }
    template<class F> void digits(F f){
        for(auto b:path){
            auto part=[&](int k,int code){while(code){int d=code%3;if(d)f(k,d==1?1:-1);code/=3;k++;}};
            part(b.a,b.l);part(b.s,b.r);
        }
    }
    bool timeup(){return Clock::now()>=deadline;}
    int walk(int i,U target,B*top=nullptr){
        if(i==int(rows.size())){
            leaves++;vector<int>x,y;
            digits([&](int k,int d){x.push_back(k);y.push_back(d);});
            if(!ck(x.size(),x.data(),y.data()))return 0;
            ansFirst=x.front();return 1;
        }
        if((++ops&8191)==0 && timeup())return 2;
        B*t=top?top:cache[i].get();
        if(!t){
            if(timeup())return 2;
            auto&r=rows[i];int g=r.h+1-r.a;
            if(g>32)return 2;
            cache[i]=make_unique<B>(r,i+1<int(rows.size())?&rows[i+1]:nullptr,r.a,g<=14);
            t=cache[i].get();
        }
        int li=0;U base=0;bool gotbase=false,incomplete=false;
        for(V b:t->Lhi)for(V a:t->L){
            if((++ops&65535)==0&&timeup())return 2;
            U need=t->p.sub(target,t->p.add(a.x,b.x));
            for(int ri=t->head[t->slot(need)];ri>=0;ri=t->link[ri]){
                V c=t->get(ri);if(!t->direct&&c.x!=need)continue;
                if(i==first){
                    int code=li?li:ri;if(!code)continue;
                    while(code%3==0)code/=3;
                    if(code%3!=1)continue;
                }
                hits++;
                if(!gotbase){
                    if(i+1<int(rows.size())){
                        auto&R=rows[i+1];
                        digits([&](int k,int d){base=d==1?R.p.sub(base,R.c[k]):R.p.add(base,R.c[k]);});
                    }
                    gotbase=true;
                }
                U nt=t->q.sub(base,t->q.add(t->q.add(a.y,b.y),c.y));
                path.push_back({t->a,t->s,li,ri});
                int z=walk(i+1,nt);path.pop_back();
                if(z==1)return 1;
                if(z==2){incomplete=true;if(timeup())return 2;}
            }
            li++;
        }
        return incomplete?2:0;
    }
    int test(int lo,int hi,int ms){
        first=0;while(first<int(rows.size())&&rows[first].h<lo)first++;
        assert(first<int(rows.size())&&rows[first].a<=lo&&rows[first].h==hi);
        deadline=Clock::now()+chrono::milliseconds(ms);
        B top(rows[first],first+1<int(rows.size())?&rows[first+1]:nullptr,lo,false);
        return walk(first,0,&top);
    }
};
extern "C" int run(int n,int a,int h,int ms,Check cb,long long*st){
    Engine e(n,cb);int z=e.test(a,h,ms);st[0]=e.ops;st[1]=e.hits;st[2]=e.leaves;return z;
}
'''
CB=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"continue.cpp";so=Path(td)/"continue.so"
    path.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],check=True)
    lib=CDLL(str(so));lib.run.argtypes=[c_int]*4+[CB,POINTER(c_longlong)]
    lib.run.restype=c_int
    def job(n,a,h,ms):
        w=[1]
        for k in range((n-1)//2):w.append(-w[-1]*(n-k)//(k+1))
        js=((n+1)%2,(n+1)%2+2)
        found=[]
        @CB
        def exact(length,x,y):
            v=[(x[i],y[i]) for i in range(length)]
            if all(sum(w[k]*(2*k-n)**j*d for k,d in v)==0 for j in js):
                found.append(v);return 1
            return 0
        st=(c_longlong*3)()
        t=monotonic();z=lib.run(n,a,h,ms,exact,st)
        print(n,(a,h),["proved empty","exact D witness only","unresolved"][z],
              "lookups/hits/integer leaves",list(st),"seconds",round(monotonic()-t,2),
              "witness",found,flush=True)
        return z

    # Compare one entire ternary first-coordinate block to direct integer enumeration.
    for n,a,h in [(15,0,2),(19,0,0),(20,0,1)]:
        j=(n+1)%2
        ok=any(any(v[a:h+1]) and all(sum((-1)**k*comb(n,k)*(2*k-n)**e*d
                                         for k,d in enumerate(v))==0 for e in (j,j+2))
               for v in product((-1,0,1),repeat=(n+1)//2))
        assert job(n,a,h,3000)==int(ok)

    for a,h,ms in [(2287,2314,49000),(275,304,49000),(3407,3436,62000),(2629,2644,105000)]:
        job(8267,a,h,ms)
```

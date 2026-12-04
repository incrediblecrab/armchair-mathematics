```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Concentrate the large-gap budget on one of the original 36 dimensions.
# For n=8267, turn 11 already excluded first difference coordinates <122.
# Join every possible first coordinate in each remaining prime gap at once.
# Store the next prime's two residues alongside the current prime's two;
# a match is passed to the next join without reconstructing the word.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <memory>
#include <vector>
using namespace std;
using U=uint32_t;
using Cl=chrono::steady_clock;
using Check=int(*)(int,const int*,const int*);
const U L=65537u,G=0x80008000u;
struct Mod{
    U p,pp,bias;
    Mod(U q=3):p(q),pp(q*L),bias(G-pp){}
    U add(U a,U b)const{U t=a+b;return t-(((t+bias)&G)>>15)*p;}
    U sub(U a,U b)const{return add(a,pp-b);}
};
struct Pair{U x,y;};
struct Row{Mod p; int a,h;vector<U> v;};
struct Table{
    int a,split,h;
    Mod p,q;
    vector<Pair> l0,l1,r0,r1;
    vector<int> head,link;
    bool direct;
    unsigned slot(U x)const{
        if(direct)return (x&65535u)*p.p+(x>>16);
        x^=x>>16;x*=0x7feb352du;x^=x>>15;
        return x&(head.size()-1);
    }
    vector<Pair> words(int a,int e,const Row& A,const Row* B){
        vector<Pair> z{{0,0}};int cap=1;for(int k=a;k<e;k++)cap*=3;
        z.reserve(cap);
        for(int k=a;k<e;k++){
            int old=z.size();z.resize(3*old);
            U x=A.v[k],y=B?B->v[k]:0;
            for(int i=0;i<old;i++){
                auto t=z[i];
                z[old+i]={p.add(t.x,x),q.add(t.y,y)};
                z[2*old+i]={p.sub(t.x,x),q.sub(t.y,y)};
            }
        }
        return z;
    }
    Table(const Row&A,const Row*B,int start,bool whole):a(start),h(A.h),p(A.p),q(B?B->p:Mod(3)){
        int g=h+1-a;
        split=whole?a:a+(g+1)/2;
        int b=a+(split-a)/2,c=split+(h+1-split)/2;
        l0=words(a,b,A,B);l1=words(b,split,A,B);
        r0=words(split,c,A,B);r1=words(c,h+1,A,B);
        int R=r0.size()*r1.size();
        size_t sz=1;while(sz<2ull*R)sz*=2;
        direct=sz>=p.p*p.p/2 && R>=1500000;
        head.assign(direct?p.p*p.p:sz,-1);
        link.resize(R);int i=0;
        for(auto t:r1)for(auto s:r0){
            int bkt=slot(p.add(s.x,t.x));
            link[i]=head[bkt];head[bkt]=i++;
        }
    }
};
struct Pick{int a,split,lo,hi;};
struct Sol{
    int n,m,j,first,firstMin;
    Check check;
    vector<Row> r;
    vector<unique_ptr<Table>> cache;
    vector<Pick> path;
    long long ops=0,leaves=0,cachemem=0;
    Cl::time_point deadline;
    Sol(int N,Check cb):n(N),m((n-1)/2),j((n+1)%2),check(cb){
        int a=0;
        auto add=[&](int p,int h,int N0){
            if(h<a)return;
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            Row row{Mod(U(p)),a,h,{}};
            int w=1;
            for(int k=0;k<=h;k++){
                int x=((2*k-n)%p+p)%p,y=(long long)w*(j?x:1)%p;
                row.v.push_back(U(y)|(U((long long)y*x%p*x%p)<<16));
                w=(-(long long)w*(N0-k)%p*inv[k+1]%p+p)%p;
            }
            r.push_back(move(row));a=h+1;
        };
        for(int p=n;p>n/2;p--){
            bool is=p>=2;for(int k=2;k*k<=p;k++)if(p%k==0){is=false;break;}
            if(is&&n-p<=m)add(p,n-p,n-p);
        }
        add(12289,m,n);cache.resize(r.size());
    }
    template<class F> void digits(F f)const{
        for(auto t:path){
            auto part=[&](int i,int code){
                for(;code;code/=3,i++)if(code%3)f(i,code%3==1?1:-1);
            };
            part(t.a,t.lo);part(t.split,t.hi);
        }
    }
    // Return 0 only for exhaustion, 1 for an exact difference witness, 2
    // for a resource limit. No partial table counts as a negative result.
    int walk(int i,U target,Table* supplied=nullptr){
        if(i==int(r.size())){
            leaves++;vector<int> ix,sg;
            digits([&](int k,int v){ix.push_back(k);sg.push_back(v);});
            return check(ix.size(),ix.data(),sg.data())?1:0;
        }
        if((++ops&8191)==0&&Cl::now()>=deadline)return 2;
        unique_ptr<Table> tmp;
        Table* t=supplied?supplied:cache[i].get();
        if(!t){
            if(Cl::now()>=deadline)return 2;
            int g=r[i].h+1-r[i].a;
            if(g>26)return 2;
            tmp=make_unique<Table>(r[i],i+1<int(r.size())?&r[i+1]:nullptr,r[i].a,g<=12);
            t=tmp.get();long long sz=t->head.size()+t->link.size();
            if(cachemem+sz<13000000){cachemem+=sz;cache[i]=move(tmp);}
        }
        bool known=false,inc=false;
        U nextBase=0;
        int li=0;
        for(auto b:t->l1)for(auto a:t->l0){
            if((++ops&32767)==0&&Cl::now()>=deadline)return 2;
            U need=t->p.sub(target,t->p.add(a.x,b.x));
            for(int ri=t->head[t->slot(need)];ri>=0;ri=t->link[ri]){
                if((++ops&32767)==0&&Cl::now()>=deadline)return 2;
                auto c=t->r0[ri%int(t->r0.size())],d=t->r1[ri/int(t->r0.size())];
                if(!t->direct&&t->p.add(c.x,d.x)!=need)continue;
                if(i==first){
                    int code=li?li:ri;
                    if(!code)continue;
                    while(code%3==0)code/=3;
                    if(code%3!=1)continue;
                }
                if(!known){
                    if(i+1<int(r.size())){
                        auto& R=r[i+1];
                        digits([&](int k,int v){nextBase=v==1?R.p.sub(nextBase,R.v[k]):
                                                                R.p.add(nextBase,R.v[k]);});
                    }
                    known=true;
                }
                U nt=t->q.sub(nextBase,t->q.add(t->q.add(a.y,b.y),t->q.add(c.y,d.y)));
                path.push_back({t->a,t->split,li,ri});
                int z=walk(i+1,nt);
                path.pop_back();
                if(z==1)return 1;
                if(z==2){inc=true;if(Cl::now()>=deadline)return 2;}
            }
            li++;
        }
        return inc?2:0;
    }
    void run(int lower,int width,int ms,int total,int*S,long long* counts){
        vector<array<int,3>> jobs;
        for(int i=0;i<int(r.size());i++){
            int a=max(r[i].a,lower),g=r[i].h+1-a;
            if(g>0&&g<=width)jobs.push_back({g,i,a});
        }
        sort(jobs.begin(),jobs.end());
        auto stop=Cl::now()+chrono::milliseconds(total);
        for(auto [g,i,a]:jobs){
            if(Cl::now()>=stop)break;
            deadline=min(stop,Cl::now()+chrono::milliseconds(ms));
            first=i;
            Table T(r[i],i+1<int(r.size())?&r[i+1]:nullptr,a,false);
            int z=walk(i,0,&T);
            for(int k=a;k<=r[i].h;k++)S[k]=z;
            if(z==1)break;
        }
        counts[0]=ops;counts[1]=leaves;
    }
};
extern "C" void run(int n,int lower,int width,int ms,int total,Check ck,int* S,long long* c){
    Sol s(n,ck);s.run(lower,width,ms,total,S,c);
}
'''
Check=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"paired.cpp";path.write_text(src)
    so=Path(td)/"paired.so"
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],check=True)
    lib=CDLL(str(so));lib.run.restype=None
    lib.run.argtypes=[c_int]*5+[Check,POINTER(c_int),POINTER(c_longlong)]
    def test(n,lower,width,ms,total):
        m=(n-1)//2;j=(n+1)%2
        w=[1]
        for k in range(m):w.append(-w[-1]*(n-k)//(k+1))
        witnesses=[]
        @Check
        def exact(length,ix,sg):
            term=[(ix[i],sg[i]) for i in range(length)]
            if not all(sum(w[k]*(2*k-n)**u*v for k,v in term)==0 for u in (j,j+2)):
                return 0
            witnesses.append(term);return 1
        status=(c_int*(m+1))(*([2]*(m+1)));counts=(c_longlong*2)()
        lib.run(n,lower,width,ms,total,exact,status,counts)
        pending=[]
        for k in range(lower,m+1):
            if status[k]!=2:continue
            if pending and pending[-1][1]==k-1:pending[-1][1]=k
            else:pending.append([k,k])
        print(n,"new first-D exclusions",list(status).count(0),"tested integer leaves",counts[1],
              "work",counts[0],"pending intervals",pending,"exact D only",witnesses,flush=True)
        return pending,witnesses
    from itertools import product
    for n in (10,15,19):
        u,w=test(n,0,32,1000,2000)
        j=(n+1)%2
        truth=any(any(v) and all(sum((-1)**k*comb(n,k)*(2*k-n)**i*t for k,t in enumerate(v))==0
                                 for i in (j,j+2)) for v in product((-1,0,1),repeat=(n+1)//2))
        assert bool(w)==truth and (truth or not u)
    test(8267,122,32,17500,235000)
```

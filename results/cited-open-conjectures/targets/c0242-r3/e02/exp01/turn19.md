```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from math import comb, gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

# Same prime-gap search. In a wide first block, bucket four short lists by
# the first residue, then join on the second residue in cache. No ternary
# assignments are sampled. A return value of 2 never proves an exclusion.
cpp = r'''
#include <algorithm>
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
    unsigned ix(U x)const{return (x>>16)*p+(x&65535u);}
};
struct Row{M p;int a,h;vector<U> v;vector<uint64_t> reachable;};
struct V{U x=0,y=0;};
vector<V> words(int a,int e,const Row&r,const Row*t){
    int N=1;for(int k=a;k<e;k++)N*=3;
    vector<V> v(N);int z=1;M q=t?t->p:M();
    for(int k=a;k<e;k++){
        U x=r.v[k],y=t?t->v[k]:0;
        for(int i=0;i<z;i++){
            V s=v[i];v[i+z]={r.p.add(s.x,x),q.add(s.y,y)};
            v[i+2*z]={r.p.sub(s.x,x),q.sub(s.y,y)};
        }
        z*=3;
    }
    return v;
}
inline int firstsign(int code){while(code&&code%3==0)code/=3;return code%3;}
struct E{int y,code,sign;U next;};
struct Buck{
    vector<E> e;vector<int> ix;
    Buck(const vector<V>&w,int p,bool orient):ix(p+1){
        for(int i=0;i<int(w.size());i++)if(!orient||firstsign(i)!=2)ix[(w[i].x&65535u)+1]++;
        for(int j=0;j<p;j++)ix[j+1]+=ix[j];
        auto pos=ix;e.resize(ix.back());
        for(int i=0;i<int(w.size());i++){
            int s=firstsign(i);
            if(!orient||s!=2)e[pos[w[i].x&65535u]++]={int(w[i].x>>16),i,s,w[i].y};
        }
    }
};
template<class Hit,class Expired>
int quarters(const Row&r,const Row*t,int start,Hit hit,Expired expired){
    int g=r.h+1-start,split=start+(g+1)/2;
    int b=start+(split-start)/2,c=split+(r.h+1-split)/2;
    auto A=words(start,b,r,t),B=words(b,split,r,t);
    auto C=words(split,c,r,t),D=words(c,r.h+1,r,t);
    int p=r.p.p;M q=t?t->p:M();
    Buck left(A,p,true),right(C,p,false);
    struct Match{int code,link,sign;U next;};
    vector<Match> matches;vector<int> head(p);
    for(int rx=0;rx<p;rx++){
        if(!(rx&31)&&expired())return 2;
        fill(head.begin(),head.end(),-1);matches.clear();
        for(int i=0;i<int(D.size());i++){
            int x=rx-int(D[i].x&65535);if(x<0)x+=p;
            int y=D[i].x>>16;
            for(int j=right.ix[x];j<right.ix[x+1];j++){
                auto a=right.e[j];int yy=a.y+y;if(yy>=p)yy-=p;
                matches.push_back({int(a.code+i*C.size()),head[yy],
                    a.sign?a.sign:firstsign(i),q.add(a.next,D[i].y)});
                head[yy]=matches.size()-1;
            }
        }
        int lx=rx?p-rx:0;
        for(int i=0;i<int(B.size());i++){
            int x=lx-int(B[i].x&65535);if(x<0)x+=p;
            int y=B[i].x>>16;
            for(int j=left.ix[x];j<left.ix[x+1];j++){
                auto a=left.e[j];int yy=a.y+y;if(yy>=p)yy-=p;
                int want=yy?p-yy:0,sg=a.sign?a.sign:firstsign(i);
                if(sg==2)continue;
                int lc=a.code+i*A.size();
                U base=q.add(a.next,B[i].y);
                for(int u=head[want];u>=0;u=matches[u].link){
                    auto z=matches[u];if(!sg&&z.sign!=1)continue;
                    int status=hit(start,split,lc,z.code,q.sub(0,q.add(base,z.next)));
                    if(status)return status;
                }
            }
        }
    }
    return 0;
}
struct Table{
    M p,q;int a,s,nr;bool direct;
    vector<V> L,H,R,T,fast;
    vector<int> head,link;
    unsigned slot(U x)const{
        if(direct)return p.ix(x);
        x^=x>>16;x*=0x7feb352dU;x^=x>>15;
        return x&(head.size()-1);
    }
    Table(const Row&r,const Row*t,int start,bool whole):p(r.p),q(t?t->p:M()),a(start){
        s=whole?a:a+(r.h+2-a)/2;
        int b=a+(s-a)/2,c=s+(r.h+1-s)/2;
        L=words(a,b,r,t);H=words(b,s,r,t);R=words(s,c,r,t);T=words(c,r.h+1,r,t);
        nr=R.size();int N=nr*int(T.size());size_t z=1;while(z<2ull*N)z*=2;
        direct=N>2000000 && p.p*p.p<3*z;
        head.assign(direct?p.p*p.p:z,-1);link.resize(N);
        if(!direct&&N<=2000000)fast.resize(N);
        int i=0;for(auto b:T)for(auto a:R){
            U x=p.add(a.x,b.x);
            if(!fast.empty())fast[i]={x,q.add(a.y,b.y)};
            auto k=slot(x);link[i]=head[k];head[k]=i++;
        }
    }
    V get(int i)const{
        if(!fast.empty())return fast[i];
        auto a=R[i%nr],b=T[i/nr];return {p.add(a.x,b.x),q.add(a.y,b.y)};
    }
};
struct Pick{int a,s,l,r;};
struct Solver{
    int n,m;Check check;vector<Row> rows;vector<unique_ptr<Table>> cache;
    vector<Pick> path;Clock::time_point deadline;
    long long ops=0,hits=0,leaves=0;
    Solver(int N,Check cb):n(N),m((n-1)/2),check(cb){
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
            U x=r.v[k];
            for(int i=0;i<z;i++){v[i+z]=r.p.add(v[i],x);v[i+2*z]=r.p.sub(v[i],x);}
            z*=3;
        }
        r.reachable.assign((r.p.p*r.p.p+63)/64,0);
        for(U t:v){int b=r.p.ix(t);r.reachable[b>>6]|=uint64_t(1)<<(b&63);}
    }
    bool reachable(Row*r,U nt){
        if(!r||r->reachable.empty())return true;
        int b=r->p.ix(nt);return (r->reachable[b>>6]>>(b&63))&1;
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
            if(Clock::now()>=deadline||r.h+1-r.a>32)return 2;
            cache[i]=make_unique<Table>(r,next,r.a,r.h+1-r.a<=14);t=cache[i].get();
        }
        if(r.h+1-t->a>=23&&next&&next->h+1-next->a<=13)prep(*next);
        bool got=false,first=path.empty();U base=0;int li=0;
        for(auto b:t->H)for(auto a:t->L){
            int lc=li++;
            if((++ops&65535)==0&&Clock::now()>=deadline)return 2;
            if(first&&firstsign(lc)==2)continue;
            U need=t->p.sub(target,t->p.add(a.x,b.x)),ab=t->q.add(a.y,b.y);
            for(int ri=t->head[t->slot(need)];ri>=0;ri=t->link[ri]){
                V c=t->get(ri);if(!t->direct&&c.x!=need)continue;
                if(first&&!lc&&firstsign(ri)!=1)continue;
                if(!got){
                    if(next)digits([&](int k,int d){base=d==1?next->p.sub(base,next->v[k]):
                                                                next->p.add(base,next->v[k]);});
                    got=true;
                }
                U nt=t->q.sub(base,t->q.add(ab,c.y));hits++;
                if(!reachable(next,nt))continue;
                path.push_back({t->a,t->s,lc,ri});
                int z=walk(i+1,nt);path.pop_back();if(z)return z;
            }
        }
        return 0;
    }
    void run(int total,int per,int*st,long long*out){
        struct Job{int g,i,a;};vector<Job> jobs;
        for(int i=0;i<int(rows.size());i++){
            int a=rows[i].a;
            while(a<=rows[i].h&&st[a]!=2)a++;
            if(a<=rows[i].h&&rows[i].h+1-a<=32)jobs.push_back({rows[i].h+1-a,i,a});
        }
        sort(jobs.begin(),jobs.end(),[](Job a,Job b){return a.g<b.g;});
        auto stop=Clock::now()+chrono::milliseconds(total);
        for(auto [g,i,a]:jobs){
            if(Clock::now()>=stop)break;
            deadline=min(stop,Clock::now()+chrono::milliseconds(per));
            auto&r=rows[i];Row*t=i+1<int(rows.size())?&rows[i+1]:nullptr;
            int z;
            if(g>=25){
                if(t&&t->h+1-t->a<=13)prep(*t);
                z=quarters(r,t,a,[&](int a,int s,int l,int ri,U nt){
                    hits++;if(!reachable(t,nt))return 0;
                    path.push_back({a,s,l,ri});int ret=walk(i+1,nt);path.pop_back();return ret;
                },[&]{return Clock::now()>=deadline;});
            }else{
                Table top(r,t,a,false);z=walk(i,0,&top);
            }
            for(int k=a;k<=r.h;k++)if(st[k]==2)st[k]=z;
            for(int j=i+1;j<int(rows.size());j++){
                if(cache[j]&&cache[j]->link.size()>60000)cache[j].reset();
                vector<uint64_t>().swap(rows[j].reachable);
            }
            if(z==1)break;
        }
        out[0]=hits;out[1]=leaves;
    }
};
extern "C" int audit(){
    for(int g=1;g<=10;g++){
        Row r{M(7),0,g-1,{},{}},t{M(13),0,g-1,{},{}};
        for(int k=0;k<g;k++){
            r.v.push_back(U(k*k%7)|(U((3*k+1)%7)<<16));
            t.v.push_back(U((k+4)%13)|(U((k*k+1)%13)<<16));
        }
        auto direct=words(0,g,r,&t);
        vector<int> seen(direct.size(),0);
        int z=quarters(r,&t,0,[&](int a,int s,int l,int ri,U nt){
            int mult=1;for(int k=0;k<s;k++)mult*=3;
            int code=l+mult*ri;
            if(direct[code].x!=0||t.p.add(direct[code].y,nt)!=0)return 1;
            seen[code]++;return 0;
        },[]{return false;});
        if(z)return 0;
        for(int i=0;i<int(seen.size());i++)
            if(seen[i]!=int(!direct[i].x&&firstsign(i)==1))return 0;
    }
    return 1;
}
extern "C" void run(int n,int total,int per,Check cb,int*st,long long*out){
    Solver s(n,cb);s.run(total,per,st,out);
}
'''
CB=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"quarter.cpp";so=Path(td)/"quarter.so";path.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],check=True)
    lib=CDLL(str(so));assert lib.audit()==1
    lib.run.argtypes=[c_int]*3+[CB,POINTER(c_int),POINTER(c_longlong)]
    lib.run.restype=None
    def job(n,lo,pending,budget):
        m=(n-1)//2
        if pending is None:pending=[(lo,m)]
        st=(c_int*(m+1))()
        for a,b in pending:
            for k in range(a,b+1):st[k]=2
        w=[1]
        for k in range(m):w.append(-w[-1]*(n-k)//(k+1))
        js=((n+1)%2,(n+1)%2+2);found=[]
        @CB
        def exact(length,x,y):
            v=[(x[i],y[i]) for i in range(length)]
            if all(sum(w[k]*(2*k-n)**j*d for k,d in v)==0 for j in js):
                found.append(v);return 1
            return 0
        counts=(c_longlong*2)()
        t=monotonic();lib.run(n,budget,35000,exact,st,counts)
        todo=[]
        for k in range(lo,m+1):
            if st[k]!=2:continue
            if todo and todo[-1][1]==k-1:todo[-1][1]=k
            else:todo.append([k,k])
        print(n,"lo",lo,"input coordinates",sum(b-a+1 for a,b in pending),
              "unresolved intervals",todo,"hits/integer leaves",list(counts),
              "seconds",round(monotonic()-t,2),"D witnesses only",found,flush=True)
        return todo,found
    stop=monotonic()+274
    old8251=[(259,288),(463,492),(969,998),(1305,1334),(1731,1760),(2271,2298),
             (2473,2502),(2629,2660),(2695,2720),(2871,2900),(3105,3132),
             (3391,3420),(3925,3954),(4051,4074)]
    for n,lo,pending in [(8197,52,[(2575,2606)]),(8217,9,[(2595,2626)]),
                         (8251,43,old8251),(8255,47,None),(8248,40,None),
                         (8254,46,None),(8240,32,None),(8224,6,None),
                         (8246,0,None),(8194,0,None),(8196,0,None),
                         (8206,0,None),(8226,0,None),(8227,0,None),
                         (8207,0,None),(8228,0,None),(8229,0,None)]:
        budget=min(44000,int(1000*(stop-monotonic())))
        if budget<3000:break
        u,w=job(n,lo,pending,budget)
        if w:break
```

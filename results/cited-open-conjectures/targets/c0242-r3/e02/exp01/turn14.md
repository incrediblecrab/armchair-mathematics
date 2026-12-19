```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ns=[8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
    8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
    8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]

# Partition the unresolved asymmetric branch by the order of the signs in
# D[k]=F(k)-F(n-k). Up to sign reversal, the branch with <=1 sign change
# consists of positive entries followed by negative entries, zeros anywhere.
# Once the first negative is used, every subsequent digit is binary.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <memory>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using U=uint32_t;
using Check=int(*)(int,const int*,const int*);
int mod(int x,int p){return x<0?x+p:(x>=p?x-p:x);}
bool prime(int x){if(x<2)return false;for(int d=2;d*d<=x;d++)if(x%d==0)return false;return true;}
struct W{int x,y;U pos,neg;};
struct B{
    int split;
    vector<W> left,right;
    vector<int> head,next;
    unsigned slot(unsigned x)const{x^=x>>16;x*=0x7feb352dU;x^=x>>15;return x&(head.size()-1);}
};
struct Layer{int p,h,a;vector<array<int,2>> c;shared_ptr<B> cache[2];};
struct Solver{
    int n,m,j;
    long long budget,look=0,leaves=0,cacheSize=0;
    Clock::time_point deadline;
    Check check;
    vector<int> ix,sg;
    vector<Layer> ls;
    Solver(int N,Check t):n(N),m((n-1)/2),j((n+1)%2),check(t){
        int a=0;
        auto add=[&](int p,int h,int N0){
            if(h<a)return;
            Layer l{p,h,a,{},{}};
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            int w=1;
            for(int k=0;k<=h;k++){
                int x=((2*k-n)%p+p)%p,y=(long long)w*(j?x:1)%p;
                l.c.push_back({y,int((long long)y*x%p*x%p)});
                w=((-(long long)w*(N0-k)%p)*inv[k+1]%p+p)%p;
            }
            ls.push_back(move(l));a=h+1;
        };
        for(int p=n;p>n/2;p--)if(prime(p)&&n-p<=m)add(p,n-p,n-p);
        add(12289,m,n);
    }
    vector<W> words(Layer&l,int a,int e,bool negonly){
        vector<W> v{{0,0,0,0}};
        for(int k=a;k<e;k++){
            int old=v.size();U bit=1u<<(k-a);
            for(int i=0;i<old;i++){
                auto t=v[i];auto c=l.c[k];
                if(!negonly&&!t.neg)
                    v.push_back({mod(t.x+c[0],l.p),mod(t.y+c[1],l.p),t.pos|bit,0});
                v.push_back({mod(t.x-c[0],l.p),mod(t.y-c[1],l.p),t.pos,t.neg|bit});
            }
        }
        return v;
    }
    shared_ptr<B> block(Layer&l,int a,bool negonly){
        if(a==l.a&&l.cache[negonly])return l.cache[negonly];
        int g=l.h+1-a;if(g>34)return {};
        auto z=make_shared<B>();z->split=a+g/2;
        z->left=words(l,a,z->split,negonly);
        z->right=words(l,z->split,l.h+1,negonly);
        int sz=1;while(sz<int(z->right.size())*2)sz*=2;
        z->head.assign(sz,-1);z->next.resize(z->right.size());
        for(int i=0;i<int(z->right.size());i++){
            auto t=z->right[i];int b=z->slot(t.x*l.p+t.y);
            z->next[i]=z->head[b];z->head[b]=i;
        }
        long long use=sz+6LL*(z->left.size()+z->right.size());
        if(a==l.a&&cacheSize+use<10000000){cacheSize+=use;l.cache[negonly]=z;}
        return z;
    }
    void append(int a,W t){
        U u=t.pos|t.neg;
        while(u){int i=__builtin_ctz(u);u&=u-1;ix.push_back(a+i);sg.push_back((t.pos>>i&1)?1:-1);}
    }
    int dfs(int q,int a,bool negonly){
        if(q==int(ls.size())){leaves++;return check(ix.size(),ix.data(),sg.data())?1:0;}
        if(budget<=0||Clock::now()>=deadline)return 2;
        auto& l=ls[q];auto z=block(l,a,negonly);if(!z)return 2;
        int x=0,y=0;
        for(int i=0;i<int(ix.size());i++){
            x=mod(x-sg[i]*l.c[ix[i]][0],l.p);
            y=mod(y-sg[i]*l.c[ix[i]][1],l.p);
        }
        bool incomplete=false;
        for(int t=0;t<int(z->left.size());t++){
            if(--budget<0||(!(t&4095)&&Clock::now()>=deadline))return 2;
            look++;auto L=z->left[t];int X=mod(x-L.x,l.p),Y=mod(y-L.y,l.p);
            for(int u=z->head[z->slot(X*l.p+Y)];u>=0;u=z->next[u]){
                auto R=z->right[u];
                if(R.x!=X||R.y!=Y||(L.neg&&R.pos))continue;
                int old=ix.size();append(a,L);append(z->split,R);
                int r=dfs(q+1,l.h+1,negonly||L.neg||R.neg);
                ix.resize(old);sg.resize(old);
                if(r==1)return 1;
                if(r==2){incomplete=true;if(budget<=0||Clock::now()>=deadline)return 2;}
            }
        }
        return incomplete?2:0;
    }
    void run(int ms,int cap,int* status,long long* stats){
        vector<array<int,3>> jobs;
        for(int q=0;q<int(ls.size());q++)for(int a=ls[q].a;a<=ls[q].h;a++)
            jobs.push_back({ls[q].h-a,q,a});
        sort(jobs.begin(),jobs.end());
        deadline=Clock::now()+chrono::milliseconds(ms);
        for(auto [width,q,a]:jobs){
            if(Clock::now()>=deadline)break;
            ix={a};sg={1};budget=cap;
            status[a]=dfs(q,a+1,false);
            if(status[a]==1)break;
        }
        stats[0]=look;stats[1]=leaves;
    }
};
extern "C" void run(int n,int ms,int cap,Check ck,int* s,long long* stats){
    Solver sol(n,ck);sol.run(ms,cap,s,stats);
}
'''
Check=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"ordered.cpp";path.write_text(src)
    so=Path(td)/"ordered.so"
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],check=True)
    lib=CDLL(str(so))
    lib.run.argtypes=[c_int,c_int,c_int,Check,POINTER(c_int),POINTER(c_longlong)]
    lib.run.restype=None
    def solve(n,ms,cap):
        m=(n-1)//2
        w=[1]
        for k in range(m):w.append(-w[-1]*(n-k)//(k+1))
        j=(n+1)%2
        witnesses=[]
        @Check
        def exact(length,ix,sg):
            term=[(ix[i],sg[i]) for i in range(length)]
            if not all(sum(w[k]*(2*k-n)**i*v for k,v in term)==0 for i in (j,j+2)):
                return 0
            witnesses.append(term);return 1
        status=(c_int*(m+1))(*([2]*(m+1)));stats=(c_longlong*2)()
        lib.run(n,ms,cap,exact,status,stats)
        return [i for i,v in enumerate(status) if v==2],witnesses,list(stats)
    for n in range(7,19):
        m=(n-1)//2;j=(n+1)%2
        brute=False
        for word in product((0,1,-1),repeat=m+1):
            s=[v for v in word if v]
            if not s or s[0]!=1 or sum(x!=y for x,y in zip(s,s[1:]))>1:continue
            if all(sum((-1)**k*comb(n,k)*(2*k-n)**i*v for k,v in enumerate(word))==0
                   for i in (j,j+2)):
                brute=True;break
        u,w,_=solve(n,1000,100000)
        assert bool(w)==brute and (brute or not u)
    for n in ns:
        u,w,stats=solve(n,6400,2200000)
        print(n,"first-D branches proved empty",(n+1)//2-len(u)-len(w),
              "unresolved",u if len(u)<=40 else (len(u),u[:16]),"join lookups/leaves",stats,
              "exact two-moment D (not a profile)",w,flush=True)
```

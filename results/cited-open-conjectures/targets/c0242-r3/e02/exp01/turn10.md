```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <memory>
#include <vector>
using namespace std;
using C=chrono::steady_clock;
using V=array<int,2>;
using Check=int(*)(int,const int*,const int*);
int md(long long x,int p){int r=x%p;return r<0?r+p:r;}
bool isp(int x){if(x<2)return false;for(int d=2;d*d<=x;d++)if(x%d==0)return false;return true;}
struct Block {
    int a,split;
    vector<V> left;
    vector<int> key,head,next;
    unsigned hash(int k)const{return (uint32_t(k)*2654435761u^(uint32_t(k)>>11))&(head.size()-1);}
};
struct Layer {
    int p,h,begin;
    vector<V> w;
    shared_ptr<Block> saved;
};
struct Search {
    int n,m,d,b,j0;
    Check check;
    vector<int> ix,val;
    vector<Layer> ls;
    long long budget,leaves=0,work=0,cache=0;
    C::time_point deadline;
    Search(int N,int D,Check ck):n(N),m(N/2-int(D&&N%2==0)),d(D),
        b(D?3:2),j0((N+D)%2),check(ck){
        int lo=0;
        auto add=[&](int p,int h,int N0){
            if(h<lo)return;
            Layer l{p,h,lo,{},nullptr};
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            int w=1;
            for(int k=0;k<=h;k++){
                int x=md(2*k-n,p),y=md((long long)w*(j0?x:1),p);
                if(!d&&2*k!=n)y=md(2*y,p);
                l.w.push_back({y,md((long long)y*x%p*x,p)});
                w=md(-(long long)w*(N0-k)%p*inv[k+1],p);
            }
            ls.push_back(move(l));lo=h+1;
        };
        for(int p=n;p>n/2;p--)if(isp(p)&&n-p<=m)add(p,n-p,n-p);
        add(12289,m,n);
    }
    vector<V> half(const Layer&l,int a,int e){
        vector<V> z{{0,0}};
        for(int i=a;i<e;i++){
            int old=z.size();z.resize(b*old);
            for(int t=0;t<old;t++)for(int s=1;s<b;s++){
                int sign=s==1?1:-1;
                z[s*old+t]={md(z[t][0]+sign*l.w[i][0],l.p),md(z[t][1]+sign*l.w[i][1],l.p)};
            }
        }
        return z;
    }
    shared_ptr<Block> block(Layer&l,int a){
        if(a==l.begin&&l.saved)return l.saved;
        int g=l.h+1-a;
        if(g>(d?23:35))return {};
        auto z=make_shared<Block>();
        z->a=a;z->split=l.h+1-(g<=(d?5:8)?g:(g+1)/2);
        z->left=half(l,a,z->split);
        auto R=half(l,z->split,l.h+1);
        int sz=1;while(sz<int(R.size())*2)sz*=2;
        z->head.assign(sz,-1);
        for(int i=0;i<int(R.size());i++){
            int k=R[i][0]*l.p+R[i][1];
            unsigned t=z->hash(k);
            z->key.push_back(k);z->next.push_back(z->head[t]);z->head[t]=i;
        }
        if(a==l.begin&&cache+sz<6000000){cache+=sz;l.saved=z;}
        return z;
    }
    void append(int k,int code){
        while(code){
            int t=code%b;code/=b;
            if(t){ix.push_back(k);val.push_back(t==1?1:-1);}
            k++;
        }
    }
    // 0: exhausted, 1: exact witness, 2: unresolved.
    int dfs(int q,int a){
        if(q==int(ls.size())){leaves++;return check(ix.size(),ix.data(),val.data())?1:0;}
        if(budget<=0||C::now()>=deadline)return 2;
        auto&l=ls[q];
        auto z=block(l,a);
        if(!z)return 2;
        int x=0,y=0;
        for(int i=0;i<int(ix.size());i++){
            x=md(x-val[i]*l.w[ix[i]][0],l.p);
            y=md(y-val[i]*l.w[ix[i]][1],l.p);
        }
        bool incomplete=false;
        for(int t=0;t<int(z->left.size());t++){
            if(--budget<0||(!(t&4095)&&C::now()>=deadline))return 2;
            work++;
            auto [s,u]=z->left[t];int k=md(x-s,l.p)*l.p+md(y-u,l.p);
            for(int v=z->head[z->hash(k)];v>=0;v=z->next[v]){
                if(z->key[v]!=k)continue;
                int old=ix.size();
                append(a,t);append(z->split,v);
                int r=dfs(q+1,l.h+1);
                ix.resize(old);val.resize(old);
                if(r==1)return 1;
                incomplete|=r==2;
                if(budget<=0||C::now()>=deadline)return 2;
            }
        }
        return incomplete?2:0;
    }
    void run(int ms,int nodecap,int*status,long long*stats){
        deadline=C::now()+chrono::milliseconds(ms);
        // Try the short branches first, so a difficult prime gap cannot
        // consume the dimension's budget before the easier cases are proved.
        vector<array<int,3>> jobs;
        for(int q=0;q<int(ls.size());q++)for(int a=max(ls[q].begin,1-d);a<=ls[q].h;a++)
            jobs.push_back({ls[q].h-a,q,a});
        sort(jobs.begin(),jobs.end());
        for(auto [width,q,a]:jobs){
            if(C::now()>=deadline)break;
            ix={a};val={1};budget=nodecap;
            status[a]=dfs(q,a+1);
            if(status[a]==1)break;
        }
        stats[0]=leaves;stats[1]=work;
    }
};
extern "C" void run(int n,int d,int ms,int cap,Check ck,int*status,long long*stats){
    Search s(n,d,ck);s.run(ms,cap,status,stats);
}
'''
Check=CFUNCTYPE(c_int,c_int,POINTER(c_int),POINTER(c_int))
with TemporaryDirectory() as td:
    path=Path(td)/"fold.cpp"
    path.write_text(src)
    libpath=Path(td)/"fold.so"
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(libpath)],check=True)
    lib=CDLL(str(libpath))
    lib.run.argtypes=[c_int,c_int,c_int,c_int,Check,POINTER(c_int),POINTER(c_longlong)]
    lib.run.restype=None
    def solve(n,d,ms,cap):
        m=n//2-int(d and n%2==0)
        weights=[1]
        for k in range(m): weights.append(-weights[-1]*(n-k)//(k+1))
        j0=(n+d)%2
        witnesses=[]
        @Check
        def exact(length,ix,val):
            terms=[(ix[i],val[i]) for i in range(length)]
            M=[sum(weights[k]*v*(2*k-n)**j*(1 if d or 2*k==n else 2)
                   for k,v in terms) for j in (j0,j0+2)]
            if M!=[0,0]:return 0
            witnesses.append(terms)
            return 1
        status=(c_int*(m+1))(*([2]*(m+1)))
        stats=(c_longlong*2)()
        lib.run(n,d,ms,cap,exact,status,stats)
        st=list(status)[1-d:]
        unknown=[i for i in range(1-d,m+1) if status[i]==2]
        print(n,"D" if d else "sym","excluded",st.count(0),"unresolved",len(unknown),
              "integer leaves",stats[0],"join lookups",stats[1],"unknowns",
              unknown if len(unknown)<=32 else unknown[:12],flush=True)
        for word in witnesses:
            if d:
                print("two-equation difference witness only",n,word,flush=True)
            else:
                S=sorted({i for k,v in word for i in (k,n-k)})
                j=0
                while True:
                    M=sum((-1)**k*comb(n,k)*k**j for k in S)
                    if M:break
                    j+=1
                print("exact profile",n,S,"first nonzero moment",j,M,flush=True)
        return st, witnesses

    # Compare against a literal degree-deficit enumeration before large runs.
    for n in (11,14,15,19):
        for d in (0,1):
            st,w=solve(n,d,500,50000)
            from itertools import product
            idx=list(range(1-d,n//2+1-int(d and n%2==0)))
            brute=any(any(v) and all(sum((-1)**k*comb(n,k)*t*(2*k-n)**j*
                         (1 if d or 2*k==n else 2) for k,t in zip(idx,v))==0
                         for j in ((n+d)%2,(n+d)%2+2))
                      for v in product((-1,0,1) if d else (0,1),repeat=len(idx)))
            assert bool(w)==brute and (brute or not st.count(2))

    for n in ns:
        solve(n,0,4000,850000)
        solve(n,1,2100,180000)
```

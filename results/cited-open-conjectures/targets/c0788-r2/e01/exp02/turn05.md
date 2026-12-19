```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

start = time.monotonic()
compiler = next((p for c in ("g++", "clang++", "c++") if (p := shutil.which(c))), None)

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
using W = uint32_t;
struct Stop {};
Clock::time_point deadline;

template<int n> struct Run {
    static constexpr int N=n*n, H=(n+1)/2, L=n*H;
    static constexpr W M=(1u<<n)-1;
    struct S { W r[2*n]{}; };
    struct Pool { W r[H]{}; };
    vector<int> pairs, neg, rep;
    vector<vector<array<int,4>>> maps;
    vector<array<int,L>> fix;
    vector<uint16_t> tab;
    vector<array<int,4>> seeds;
    array<Pool,L> adj{};
    array<int,n> path{};
    uint64_t nodes=0;
    int rank=0;

    static W sr(const S &s,int x,int y,int t) {
        W a=s.r[t+n-y], b=s.r[t+y];
        return ((a<<x)|(a>>(n-x))|(b>>x)|(b<<(n-x)))&M;
    }
    static S extend(const S &s,const S &other,int p) {
        S out;
        for(int t=0;t<n;t++) out.r[t+n]=out.r[t]=s.r[t]|sr(other,p%n,p/n,t);
        return out;
    }
    static W bit(int p) { return 1u<<(p%n); }
    static bool has(const S &s,int p) {return s.r[p/n]&bit(p);}
    int add(int a,int b) {
        return (a%n+b%n)%n + n*((a/n+b/n)%n);
    }
    void certificate() {
        vector<int> A;
        vector<char> e(N),o(N); e[0]=1;
        for(int j=0;j<n-1;j++) {
            int p=path[j];
            A.push_back(p); A.push_back(neg[p]);
            auto ee=e, oo=o;
            for(int i=0;i<N;i++) for(int q:{p,neg[p]}) {
                if(e[i]) oo[add(i,q)]=1;
                if(o[i]) ee[add(i,q)]=1;
            }
            e.swap(ee); o.swap(oo);
        }
        int z=path[n-1]; A.push_back(z);
        sort(A.begin(),A.end());
        assert(int(A.size())==2*n-1 && adjacent_find(A.begin(),A.end())==A.end());
        vector<vector<char>> d(n+1,vector<char>(N)); d[0][0]=1;
        for(int p:A) for(int k=n;k>0;k--) for(int i=0;i<N;i++)
            if(d[k-1][i]) d[k][add(i,p)]=1;
        assert(!o[0] && !e[neg[z]] && !d[n][0]);
        cout<<"COUNTEREXAMPLE n="<<n<<" P=";
        for(int j=0;j<n-1;j++) cout<<"("<<path[j]%n<<","<<path[j]/n<<") ";
        cout<<"z=("<<z%n<<","<<z/n<<") 0 in O=false -z in E=false |Sigma_n(A)|="
            <<count(d[n].begin(),d[n].end(),1)<<endl;
        exit(0);
    }
    void dfs(const S &e,const S &o,Pool avail,int ac,int need) {
        if((++nodes%65536)==0 && Clock::now()>deadline) throw Stop{};
        if(ac<need) return;
        if(need==1) {
            for(int y=0;y<H;y++) if(avail.r[y]) {
                path[n-1]=n*y+__builtin_ctz(avail.r[y]); certificate();
            }
            abort();
        }
        Pool rem=avail;
        int nr=ac;
        for(int j=0;j<need-1;j++) {
            if(nr<=need-1-j) return;
            Pool layer=rem;
            for(int y=0;y<H;y++) while(layer.r[y]) {
                int x=__builtin_ctz(layer.r[y]), p=x+n*y;
                rem.r[y]^=1u<<x; layer.r[y]^=1u<<x; --nr;
                for(int t=y;t<H;t++)
                    layer.r[t]&=sr(o,x,y,t)|~adj[p].r[t];
            }
        }
        for(int y=0;y<H;y++) while(rem.r[y] && ac>=need) {
            int x=__builtin_ctz(rem.r[y]),p=x+n*y;
            rem.r[y]^=1u<<x; avail.r[y]^=1u<<x; --ac;
            Pool nxt;
            int c=0;
            for(int t=0;t<H;t++) {
                nxt.r[t]=avail.r[t]&adj[p].r[t]&~sr(o,x,y,t);
                c+=__builtin_popcount(nxt.r[t]);
            }
            if(c>=need-1) {
                path[n-need]=p;
                dfs(extend(e,o,p),extend(o,e,p),nxt,c,need-1);
            }
        }
    }
    int image(const array<int,4> &m,int p) {
        int x=p%n,y=p/n;
        return rep[(m[0]*x+m[1]*y)%n+n*((m[2]*x+m[3]*y)%n)];
    }
    uint16_t &at(int a,int b,int c) { return tab[(a*L+b)*L+c]; }
    // Rank of any four distinct classes. A quadruple lacking a primitive
    // vertex cannot have a rooted image and places no restriction.
    int level(int a,int b,int c,int d) {
        if(a==1) return at(b,c,d);
        if(maps[a].empty()) {
            if(!maps[b].empty()) swap(a,b);
            else if(!maps[c].empty()) swap(a,c);
            else if(!maps[d].empty()) swap(a,d);
            else return 65535;
        }
        const auto &f=fix[a];
        return at(f[b],f[c],f[d]);
    }
    bool run(int first) {
        neg.resize(N); rep.resize(N); maps.resize(L); fix.resize(L);
        for(int p=0;p<N;p++) {
            neg[p]=(n-p%n)%n+n*((n-p/n)%n);
            rep[p]=min(p,neg[p]);
            if(p && rep[p]==p) pairs.push_back(p);
        }
        Pool all{},non{};
        int nc=0;
        for(int p:pairs) {
            int x=p%n,y=p/n;
            all.r[y]|=bit(p);
            if(gcd(gcd(x,y),n)!=1) {
                non.r[y]|=bit(p); ++nc; continue;
            }
            for(int a=0;a<n;a++) for(int b=0;b<n;b++) if((a*x+b*y)%n==1)
                for(int t=1;t<n;t++) if(gcd(t,n)==1)
                    maps[p].push_back({a,b,((n-y)*t)%n,(x*t)%n});
            assert(!maps[p].empty());
            for(int q:pairs) fix[p][q]=image(maps[p][0],q);
            assert(fix[p][p]==1);
        }
        S initial,empty;
        initial.r[0]=initial.r[n]=1;
        adj.fill(all);
        dfs(initial,empty,non,nc,n);
        cout<<"n="<<n<<" nonprimitive-only exhausted"<<endl;
        tab.resize(L*L*L);
        for(int i:pairs) if(i!=1) for(int j:pairs) if(j>i)
            for(int k:pairs) if(k>j&&!at(i,j,k)) {
                array<int,4> s={1,i,j,k}; seeds.push_back(s);
                int r=seeds.size(); assert(r<65535);
                for(int h=0;h<4;h++) for(const auto &m:maps[s[h]]) {
                    int v[3],w=0;
                    for(int t=0;t<4;t++) if(t!=h) v[w++]=image(m,s[t]);
                    int a=v[0],b=v[1],c=v[2];
                    assert(!at(a,b,c)||at(a,b,c)==r);
                    at(a,b,c)=at(b,a,c)=at(c,b,a)=at(b,c,a)=at(a,c,b)=at(c,a,b)=r;
                }
            }
        cout<<"n="<<n<<" rooted four-pair seeds="<<seeds.size()
            <<" first seed in this run="<<first<<endl;
        if(n==15) assert(seeds.size()==975);
        if(n==25) assert(seeds.size()==3421);
        auto last=Clock::now();
        try {
            for(rank=first;rank<=int(seeds.size());rank++) {
                if(Clock::now()>deadline) throw Stop{};
                if(Clock::now()-last>chrono::seconds(30)) {
                    cout<<"n="<<n<<" first unfinished seed="<<rank<<" nodes="<<nodes<<endl;
                    last=Clock::now();
                }
                auto s=seeds[rank-1]; int i=s[1],j=s[2],k=s[3];
                S e=initial,o=empty;
                for(int p:s) {
                    S ee=extend(e,o,p); o=extend(o,e,p); e=ee;
                }
                if(has(o,0)) continue;
                Pool pool; vector<int> cand;
                for(int p:pairs) if(p>k&&!has(e,p)&&at(i,j,p)>=rank&&at(i,k,p)>=rank
                                     &&at(j,k,p)>=rank&&level(i,j,k,p)>=rank) {
                    cand.push_back(p); pool.r[p/n]|=bit(p); adj[p]=Pool{};
                }
                if(int(cand.size())<n-4) continue;
                for(size_t a=0;a<cand.size();a++) for(size_t b=a+1;b<cand.size();b++) {
                    int p=cand[a],q=cand[b];
                    if(at(i,p,q)<rank||at(j,p,q)<rank||at(k,p,q)<rank||
                       has(o,add(p,q))||has(o,add(p,neg[q]))||
                       level(i,j,p,q)<rank||level(i,k,p,q)<rank||level(j,k,p,q)<rank)
                        continue;
                    adj[p].r[q/n]|=bit(q); adj[q].r[p/n]|=bit(p);
                }
                copy(s.begin(),s.end(),path.begin());
                dfs(e,o,pool,cand.size(),n-4);
            }
        } catch(Stop&) {
            cout<<"PARTIAL n="<<n<<" first unfinished seed="<<rank<<"/"<<seeds.size()
                <<" nodes="<<nodes<<endl; return false;
        }
        cout<<"EXHAUSTED n="<<n<<" seeds "<<first<<".."<<seeds.size()
            <<" nodes="<<nodes<<" surviving n-pair sets=0"<<endl;
        return true;
    }
};

int main(int argc,char **argv) {
    deadline=Clock::now()+chrono::seconds(atoi(argv[1]));
    if(!Run<15>().run(1)) return 0;
    // The preceding Python search already exhausted 1..247 for n=25.
    if(!Run<25>().run(248)) return 0;
    if(Clock::now()+chrono::seconds(7)<deadline) Run<27>().run(1);
}
'''

if compiler:
    with tempfile.TemporaryDirectory() as d:
        src, exe = Path(d)/"pairs.cpp", Path(d)/"pairs"
        src.write_text(source)
        subprocess.run([compiler, "-O3", "-march=native", "-std=c++17",
                        str(src), "-o", str(exe)], check=True)
        subprocess.run([str(exe), str(max(1, int(286-(time.monotonic()-start))))], check=True)
else:
    # Exact reference family using ordinary coordinate arrays, without a compiler.
    import numpy as np
    for n in (25,35,49,63,75,81):
        E=np.zeros((n,n),dtype=bool)
        O=E.copy()
        E[0,0]=True
        occupied=E.copy()
        occupied[0,0]=False
        for x in range(n-1):
            p=(x,1)
            q=(-x,-1)
            E,O=(E|np.roll(O,p,(0,1))|np.roll(O,q,(0,1)),
                 O|np.roll(E,p,(0,1))|np.roll(E,q,(0,1)))
            occupied[p]=occupied[q]=True
        print(n,"height-one 0 in O",bool(O[0,0]),"|E|",int(E.sum()),
              "successful z",int((~E & ~occupied).sum()),flush=True)
```

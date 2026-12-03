```python
from pathlib import Path
import tempfile, subprocess, shutil, time
from collections import Counter
import os

work = Path(tempfile.mkdtemp(prefix="flag35_", dir=".")).resolve()
print("work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
#include <numeric>
using namespace std;
using K = uint64_t;
using Byte = unsigned char;
using T = array<int,7>;
struct Edge {
    int u,v;
    array<Byte,20> q{}, qt{};
};
struct Flags {
    int p,m,N,F,nt,one=0;
    vector<int> reps,ty,sz,orb;
    int rot[128][7]{}, ma[7][20]{};
    vector<K> nodes;
    vector<int> dim;
    vector<Edge> edges;
    vector<Byte> poss;
    int pc(int x) const {return __builtin_popcount((unsigned)x);}
    int hi(int x) const {return 31-__builtin_clz((unsigned)x);}
    int row(K U,int i) const {return (U>>(7*i))&127;}
    K extend(K U,int x) const {
        for(int i=p-1;i>=0;i--) if((x>>i)&1) x^=row(U,i);
        if(!x) return U;
        int j=hi(x);
        for(int i=j+1;i<p;i++) if((row(U,i)>>j)&1) U^=K(x)<<(7*i);
        return U|(K(x)<<(7*j));
    }
    K rotate_space(K U,int h) const {
        K V=0;
        for(int i=0;i<p;i++) V=extend(V,rot[row(U,i)][h]);
        return V;
    }
    array<Byte,128> ranks(K U) const {
        array<Byte,128> r{};
        int d=0;
        vector<int> words{0};
        for(int i=0;i<p;i++) if(int x=row(U,i)){
            int n=words.size();
            for(int j=0;j<n;j++) words.push_back(x^words[j]);
            d++;
        }
        for(int x:words) r[x]=1;
        for(int i=1;i<N;i*=2) for(int s=0;s<N;s++) if(s&i) r[s]+=r[s^i];
        array<Byte,128> ans{};
        for(int s=0;s<N;s++) ans[s]=d-hi(r[F^s]);
        return ans;
    }
    template<class Fun>
    void multiset(Fun f) const {
        T t{};
        auto go=[&](auto& self,int j,int lo)->void {
            if(j==m){f(t);return;}
            for(int i=lo;i<nt;i++){t[j]=i;self(self,j+1,i);}
        };
        go(go,0,0);
    }
    int key(const T& t) const {
        int z=0;
        for(int j=0;j<m;j++) z=z*nt+t[j];
        return z;
    }
    bool canonical(const T& t) const {
        for(int a=2;a<p;a++){
            T q{};
            for(int j=0;j<m;j++) q[j]=ma[a][t[j]];
            sort(q.begin(),q.begin()+m);
            if(q<t)return false;
        }
        return true;
    }
    Flags(int pp):p(pp),m(35/pp),N(1<<p),F(N-1),ty(N) {
        for(int i=0;i<p;i++)one|=1<<(3*i);
        for(int s=0;s<N;s++){
            for(int h=0;h<p;h++) rot[s][h]=((s<<h)|(s>>(p-h)))&F;
            if(*min_element(rot[s],rot[s]+p)==s) reps.push_back(s);
        }
        nt=reps.size();
        for(int i=0;i<nt;i++){
            int s=reps[i];
            for(int h=0;h<p;h++) ty[rot[s][h]]=i;
            sz.push_back(pc(s));orb.push_back(s==0||s==F?1:p);
        }
        for(int a=1;a<p;a++)for(int i=0;i<nt;i++){
            int v=0;
            for(int j=0;j<p;j++)if(reps[i]>>j&1)v|=1<<(a*j%p);
            ma[a][i]=ty[v];
        }
        unordered_map<K,int> owner;
        unordered_map<K,array<Byte,128>> cache;
        owner[0]=0;nodes.push_back(0);dim.push_back(0);
        auto rankof=[&](K U)->const array<Byte,128>& {
            auto it=cache.find(U);
            if(it!=cache.end())return it->second;
            return cache.emplace(U,ranks(U)).first->second;
        };
        for(int u=0;u<(int)nodes.size();u++){
            K U=nodes[u];
            int free=0;
            for(int i=0;i<p;i++)if(!row(U,i))free|=1<<i;
            bool cyc=rotate_space(U,1)==U;
            vector<int> taken;
            auto &ru=rankof(U);
            for(int x=free;x;x=(x-1)&free){
                K V=extend(U,x);
                int v;
                auto it=owner.find(V);
                if(it==owner.end()){
                    v=nodes.size();
                    nodes.push_back(V);dim.push_back(dim[u]+1);
                    for(int h=0;h<p;h++)owner[rotate_space(V,h)]=v;
                }else v=it->second;
                if(cyc){
                    if(find(taken.begin(),taken.end(),v)!=taken.end())continue;
                    taken.push_back(v);
                }
                assert(v>u);
                auto &rv=rankof(V);
                Edge e{};e.u=u;e.v=v;
                for(int t=0;t<nt;t++){
                    int q=0;
                    for(int h=0;h<p;h++){
                        int s=rot[reps[t]][h];
                        int inc=rv[s]-ru[s];assert(inc==0||inc==1);
                        q|=inc<<h;
                    }
                    e.q[t]=q;e.qt[t]=ty[q];
                }
                edges.push_back(e);
            }
        }
        assert(owner.size()==(p==5?374:29212));
        int L=1;for(int j=0;j<m;j++)L*=nt;
        poss.resize(L);
        // Necessary test after allowing each fiber an independent phase.
        // Ternary-width lanes add the p indicators with no carries (m<=7).
        int lane[128]{};
        for(int s=0;s<N;s++)for(int i=0;i<p;i++)if(s>>i&1)lane[s]|=1<<(3*i);
        multiset([&](T t){
            int sum=0;
            vector<int> q;
            for(int i=0;i<m;i++)if(orb[t[i]]!=1){
                sum+=sz[t[i]];q.push_back(reps[t[i]]);
            }
            int value=q.empty()?2:0;
            if(!q.empty()&&sum%p==0){
                int goal=sum/p*one;
                auto go=[&](auto& self,int j,int acc)->bool {
                    if(j==(int)q.size())return acc==goal;
                    for(int h=0;h<p;h++)
                        if(self(self,j+1,acc+lane[rot[q[j]][h]]))return true;
                    return false;
                };
                value=go(go,1,lane[q[0]]);
            }
            do {poss[key(t)]=value;}while(next_permutation(t.begin(),t.begin()+m));
        });
        printf("p=%d nodes=%zu edge orbits=%zu\n",p,nodes.size(),edges.size());
    }
    int state(const Edge& e,const T& t) const {
        auto &q=e.qt;
        int z=(((q[t[0]]*nt+q[t[1]])*nt+q[t[2]])*nt+q[t[3]])*nt+q[t[4]];
        if(m==7)z=(z*nt+q[t[5]])*nt+q[t[6]];
        return poss[z];
    }
    // Return 0=even independent phases cannot work, 2=strict flag,
    // 1=needs exact phases and clique checks; core lists only edges on a
    // potential complete path. All translates are checked on actual edges later.
    int sieve(const T& t,vector<int>& core) const {
        core.clear();
        vector<Byte> dp(nodes.size());dp[0]=2;
        for(auto &e:edges)if(dp[e.u]>dp[e.v]){
            int d=min<int>(state(e,t),dp[e.u]);
            if(d>dp[e.v])dp[e.v]=d;
        }
        if(dp.back()!=1)return dp.back();
        vector<Byte> rev(nodes.size());rev.back()=1;
        for(int i=int(edges.size())-1;i>=0;i--){
            auto &e=edges[i];
            if(dp[e.u]&&rev[e.v]&&state(e,t)){
                core.push_back(i);rev[e.u]=1;
            }
        }
        reverse(core.begin(),core.end());
        return 1;
    }
};
'''
(work/"flags.hpp").write_text(src)
driver = r'''
#include "flags.hpp"
int main(int argc,char**argv){
    Flags f(atoi(argv[1]));int m=f.m;
    long long counters[3]{},sum=0,mx=0;
    map<int,long long> hist;
    vector<int> core;
    f.multiset([&](const T&t){
        if(!f.canonical(t))return;
        int b=0;
        for(int j=0;j<m;j++)b+=f.sz[t[j]];
        if(b<4||b>25)return;
        int s=f.sieve(t,core);counters[s]++;
        if(s==1){
            long long k=core.size();
            sum+=k;mx=max(mx,k);
            hist[63-__builtin_clzll(k)]++;
        }
    });
    printf("canonical target multisets: impossible %lld ambiguous %lld strict %lld; ambiguous core edges sum %lld max %lld\n",
         counters[0],counters[1],counters[2],sum,mx);
    printf("ambiguous by floor(log2(core edge count)):");
    for(auto x:hist)printf(" %d:%lld",x.first,x.second);
    puts("");
}
'''
(work/"sieve.cpp").write_text(driver)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","sieve.cpp","-o","sieve"], cwd=work, check=True)
for p in (5,7):
    start=time.monotonic()
    subprocess.run(["./sieve",str(p)],cwd=work,check=True)
    print("seconds:", round(time.monotonic()-start,2),flush=True)
```

```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using T=array<int,3>;
using A=array<int,8>;
using U=uint32_t;
using Clock=chrono::steady_clock;
struct H{size_t operator()(const T& t)const noexcept{
    return (uint64_t(t[0])*1000003+t[1])*1000033+t[2];
}};
struct DFA{
    int ell,n,root,w[48]={},row[48][48]={};
    T total;
    vector<U> bad[2],future[2];
    vector<T> next;
    unordered_map<T,int,H> canon;
    long long accepted=0,vis=0;
    Clock::time_point deadline;
    DFA(int e,T sizes,Clock::time_point dl):ell(e),n(sizes[0]+sizes[1]+sizes[2]),
        total(sizes),deadline(dl){
        next.resize(2);
        for(int s=0;s<2;++s){
            int q=total[1-s]+total[2];
            if(q!=ell-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int k=0;k<=q;++k)future[s][k]=(lim-1)^((1<<k)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int sum:{ell+1,ell+2}){
                    int z=sum-r;
                    if(z>=1&&z<=ell&&z!=r)mask|=1<<(z-1-(z>r));
                }
                for(int h=0;h<lim;++h)if(!(h&mask))bad[s][h]|=1u<<g;
            }
        }
        root=build(0,T{},0,0,0,0);
        canon.clear();canon.rehash(0);
    }
    int build(int p,T count,U g0,U g1,U r0,U r1){
        if((++vis&1048575)==0&&Clock::now()>deadline)throw runtime_error("DFA time limit");
        U gaps[]={g0,g1},reds[]={r0,r1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-count[s];
            U can=reds[s]|(count[1-s]<total[1-s]?future[s][k]:0u);
            U illegal=bad[s][can];
            if((illegal&gaps[s]) ||
             (count[s]<total[s]&&!((~illegal)&(((1u<<ell)-1)&(~0u<<k)))))return 0;
        }
        if(p==n){++accepted;return 1;}
        T children{};
        for(int a=0;a<3;++a)if(count[a]<total[a]){
            int col=1;
            bool fail=false;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(a+w[i]==1)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=ell){fail=true;break;}
                row[p+1][i]=max(row[p][i],L);
                col=max(col,R);
            }
            if(fail)continue;
            row[p+1][p]=0;w[p]=a;
            U G=g0,H=g1,I=r0,J=r1;
            if(a==0){G|=1u<<(p-count[0]);J|=1u<<(p-count[1]);}
            if(a==1){H|=1u<<(p-count[1]);I|=1u<<(p-count[0]);}
            ++count[a];children[a]=build(p+1,count,G,H,I,J);--count[a];
        }
        if(children==T{})return 0;
        auto [it,ins]=canon.emplace(children,int(next.size()));
        if(ins)next.push_back(children);
        return it->second;
    }
};
struct Five{
    using Q=array<int,5>;
    struct HQ{size_t operator()(const Q& t)const noexcept{
        uint64_t z=17;for(int a:t)z=z*1000003+a;return z;
    }};
    int m,n,ell,root,w[48]={},row[48][48]={};
    Q total;
    vector<Q> next;
    unordered_map<Q,int,HQ> canon;
    vector<DFA*> D;vector<Q> digit;
    uint64_t vis=0,accepted=0,projreject=0,pathreject=0;
    Clock::time_point deadline;
    Five(int m,Q counts,map<T,unique_ptr<DFA>>& cache,Clock::time_point dl):
        m(m),n(0),ell(2*m+2),total(counts),deadline(dl){
        for(int a:total)n+=a;
        next.resize(2);
        // Two overlapping four-letter induced graphs, plus the union of
        // the two end cliques. In the last projection only cross-edges
        // between {0,1} and {3,4} can be red; declaring all red is safe.
        vector<Q> templates={{0,2,2,1,-1},{-1,0,2,2,1},{0,0,2,1,1}};
        for(auto f:templates){
            T size{};
            for(int a=0;a<5;++a)if(f[a]>=0)size[f[a]]+=total[a];
            if(size[0]>size[1]){
                swap(size[0],size[1]);for(int &x:f)if(x==0||x==1)x=1-x;
            }
            // Only compile the small or doubly-tight ternary projections.
            if(size[0]>m+1||size[1]>2*m||size[2]>2*m)continue;
            if(size[1]>m+1&&size[0]>1)continue;
            if(!cache.count(size)){
                cache[size]=make_unique<DFA>(ell,size,deadline);
                auto &d=*cache[size];
                cout<<"m "<<m<<" ternary "<<size[0]<<","<<size[1]<<","<<size[2]
                    <<" accepted "<<d.accepted<<" states "<<d.next.size()<<endl;
            }
            D.push_back(cache[size].get());digit.push_back(f);
        }
        T states{};
        for(int j=0;j<int(D.size());++j)states[j]=D[j]->root;
        root=build(0,counts,states);
        canon.clear();canon.rehash(0);
    }
    int build(int p,Q rem,const T& state){
        if((++vis&262143)==0&&Clock::now()>deadline)throw runtime_error("five-type time limit");
        if(p==n){++accepted;return 1;}
        Q ch{};
        for(int a=0;a<5;++a)if(rem[a]){
            T st=state;bool ok=true;
            for(int j=0;j<int(D.size());++j)if(digit[j][a]>=0){
                st[j]=D[j]->next[st[j]][digit[j][a]];
                if(!st[j]){ok=false;break;}
            }
            if(!ok){++projreject;continue;}
            int col=1;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(abs(w[i]-a)>2)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=ell){ok=false;break;}
                row[p+1][i]=max(row[p][i],L);col=max(col,R);
            }
            if(!ok){++pathreject;continue;}
            w[p]=a;row[p+1][p]=0;
            --rem[a];ch[a]=build(p+1,rem,st);++rem[a];
        }
        if(ch==Q{})return 0;
        auto [it,ins]=canon.emplace(ch,int(next.size()));
        if(ins)next.push_back(ch);
        return it->second;
    }
};
// Join exactly the five-type languages, minimizing each product before
// the next join. Each symbol absent from a projection is a self-loop.
struct Lang{
    int mask,root;
    vector<A> t;
};
struct HA{size_t operator()(const A& t)const noexcept{
    uint64_t v=23;for(int a:t)v=v*1000003+a;return v;
}};
Lang join(const Lang& l,const Lang& r,Clock::time_point dl){
    Lang o{l.mask|r.mask,0,vector<A>(2)};
    unordered_map<uint64_t,int> memo;
    unordered_map<A,int,HA> canon;
    auto rec=[&](auto &self,int x,int y)->int{
        if(!x||!y)return 0;
        if(x==1&&y==1)return 1;
        uint64_t key=uint64_t(x)<<32|unsigned(y);
        auto it=memo.find(key);if(it!=memo.end())return it->second;
        if((memo.size()&65535)==0){
            if(Clock::now()>dl)throw runtime_error("join time limit");
            if(memo.size()>3600000||o.t.size()>1900000)throw runtime_error("join state budget");
        }
        A ch{};
        for(int a=0;a<8;++a)if(o.mask>>a&1){
            int X=(l.mask>>a&1)?l.t[x][a]:x,Y=(r.mask>>a&1)?r.t[y][a]:y;
            if(X&&Y)ch[a]=self(self,X,Y);
        }
        int z=0;
        if(ch!=A{}){
            auto [i,ins]=canon.emplace(ch,int(o.t.size()));z=i->second;
            if(ins)o.t.push_back(ch);
        }
        memo[key]=z;return z;
    };
    o.root=rec(rec,l.root,r.root);
    cout<<"join mask "<<o.mask<<" explored "<<memo.size()<<" minimized "<<o.t.size()
        <<" root "<<o.root<<endl;return o;
}
void run(int m,int seconds){
    auto start=Clock::now(),dl=start+chrono::seconds(seconds);
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    map<T,unique_ptr<DFA>> cache;
    map<Five::Q,unique_ptr<Five>> fives;
    map<int,Lang> base;
    A mult;for(int a=0;a<8;++a)mult[a]=(a==0||a==3||a==6)?1:m;
    for(int t:{0,2,3,7,4,6,5}){
        Five::Q cnt,rev;
        for(int a=0;a<5;++a)cnt[a]=mult[(t+a)%8];
        rev=cnt;reverse(rev.begin(),rev.end());
        bool flip=rev<cnt;if(flip)cnt=rev;
        if(!fives.count(cnt)){
            auto d=make_unique<Five>(m,cnt,cache,dl);
            cout<<"m "<<m<<" five ";
            for(int x:cnt)cout<<x<<",";
            cout<<" visits "<<d->vis<<" accepted "<<d->accepted<<" DFA "<<d->next.size()
                <<" projection/path rejects "<<d->projreject<<"/"<<d->pathreject
                <<" seconds "<<elapsed()<<endl;
            fives[cnt]=move(d);
        }
        auto &d=*fives[cnt];Lang L{0,d.root,vector<A>(d.next.size())};
        for(int h=0;h<5;++h){
            int a=(t+(flip?4-h:h))%8;L.mask|=1<<a;
            for(int i=2;i<int(L.t.size());++i)L.t[i][a]=d.next[i][h];
        }
        base[t]=move(L);
        if(t==2){
            // A six-letter join is smaller than the full product.
            cout<<"m "<<m<<" testing overlap of windows 7 and 0 later"<<endl;
        }
    }
    fives.clear();cache.clear();
    Lang a=join(base[7],base[0],dl);
    Lang b=join(base[2],base[3],dl);
    Lang c=join(base[4],base[5],dl);
    Lang d=join(c,base[6],dl);
    a=join(a,b,dl);
    a=join(a,d,dl);
    if(!a.root){cout<<"m "<<m<<" EXCLUDED by five-letter projections alone"<<endl;return;}
    vector<uint64_t> count(a.t.size());count[1]=1;bool overflow=false;
    for(int i=2;i<int(a.t.size());++i)for(int j:a.t[i]){
        if(UINT64_MAX-count[i]<count[j])overflow=true;
        count[i]+=count[j];
    }
    cout<<"m "<<m<<" all five-window join survives, words "<<count[a.root]
        <<(overflow?" (mod 2^64)":"")<<endl;
}
int main(){
    for(auto [m,s]:{pair<int,int>{6,57},{7,190},{8,24}}){
        try{run(m,s);}catch(const runtime_error &e){cout<<"m "<<m<<" INCOMPLETE "<<e.what()<<endl;}
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"windows")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```

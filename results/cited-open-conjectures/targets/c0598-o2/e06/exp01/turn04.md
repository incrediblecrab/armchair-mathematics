```python
import itertools, subprocess, tempfile
from pathlib import Path
import networkx as nx

def rows(g):
    return [sum(1 << j for j in g[i]) for i in range(len(g))]

atlas = nx.graph_atlas_g()
seeds = [rows(g) for g in atlas if len(g) == 7]
shapes = [rows(g) for g in atlas if len(g) == 6]
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=unsigned;
using V=__uint128_t;
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
int iv(V x){return (unsigned long long)x?__builtin_ctzll((unsigned long long)x):64+__builtin_ctzll((unsigned long long)(x>>64));}
U B(int i){return 1u<<i;}
V M(int i){return V(1)<<i;}
#define EACH(i,s) for(U T##i=(s),i;T##i&&((i=id(T##i)),true);T##i&=T##i-1)
constexpr int f=7,d=6,u=7;
struct G{
    array<U,14>a{};int n=0;
    void add(U x){a[n]=x;EACH(i,x)a[i]|=B(n);n++;}
    U comp(U left)const{
        U b=left&-left,s=b;
        while(b){U t=0;EACH(i,b)t|=a[i];b=t&left&~s;s|=b;}return s;
    }
    bool path(int i,U s,int k)const{
        U x=a[i]&s;if(k==1)return x;
        EACH(j,x)if(path(j,s&~a[i],k-1))return true;return false;
    }
    bool p6()const{
        for(int i=n-1;i>=0;i--)if(path(i,(B(n)-1)^B(i),5))return true;
        return false;
    }
    bool fold()const{
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(i!=j && !(a[i]&~(a[j]|B(j))))return true;
        return false;
    }
};
vector<array<int,7>> autos(const G&g){
    array<int,7> p{};iota(p.begin(),p.end(),0);
    vector<array<int,7>> ans;
    do{
        bool ok=true;
        for(int i=0;ok&&i<g.n;i++){
            if(pc(g.a[i])!=pc(g.a[p[i]])){ok=false;break;}
            for(int j=0;j<i;j++)if(!!(g.a[i]&B(j))!=!!(g.a[p[i]]&B(p[j]))){ok=false;break;}
        }
        if(ok)ans.push_back(p);
    }while(next_permutation(p.begin(),p.begin()+g.n));
    return ans;
}
bool two(const G&g){
    U a[2][128]={},s[14][14],t[14][14],q[14][14];
    for(int h=0;h<2;h++)for(U x=1;x<128;x++){
        int i=id(x)+7*h;a[h][x]=a[h][x&(x-1)]|g.a[i]|B(i);
    }
    for(int i=0;i<14;i++)for(int j=0;j<14;j++)
        if(!(s[i][j]=16383&~(B(i)|B(j)|g.a[i]|g.a[j])))return true;
    for(;;){
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=s[i][j];t[i][j]=a[0][x&127]|a[1][x>>7];
        }
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=t[i][j];EACH(k,g.a[i])x&=t[k][j];q[i][j]=x;
        }
        bool ch=false;
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=s[i][j]&q[i][j];EACH(k,g.a[j])x&=q[i][k];
            if(!x)return true;ch|=x!=s[i][j];s[i][j]=x;
        }
        if(!ch)return false;
    }
}
string canon(const G&g,vector<U> p){
    for(;;){
        vector<U> q;
        for(U t:p){
            map<vector<int>,U> m;
            EACH(i,t){vector<int> v;for(U s:p)v.push_back(pc(g.a[i]&s));m[v]|=B(i);}
            for(auto&e:m)q.push_back(e.second);
        }
        if(q.size()==p.size())break;p.swap(q);
    }
    if(int(p.size())==g.n){
        string s;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++)
            s+=char('0'+!!(g.a[id(p[j])]&p[i]));return s;
    }
    int h=-1;for(int i=0;i<(int)p.size();i++)if(pc(p[i])>1&&(h<0||pc(p[i])<pc(p[h])))h=i;
    string best;
    EACH(i,p[h]){
        auto q=p;q[h]^=B(i);q.insert(q.begin()+h,B(i));auto z=canon(g,q);
        if(best.empty()||z<best)best=z;
    }
    return best;
}
struct Seed{
    G F,base;vector<U> comps,need;U dil[128]={};
    V ms=0,first=0,compat[2][128]={};
    bool win(const G&g,U R)const{
        U s[14],t[14];
        for(int i=0;i<g.n;i++)if(!(s[i]=R&~(g.a[i]|B(i))))return true;
        for(;;){
            for(int i=0;i<g.n;i++)t[i]=dil[s[i]];
            bool ch=false;
            for(int i=0;i<g.n;i++){
                U x=s[i]&t[i];EACH(j,g.a[i])x&=t[j];
                if(!x)return true;ch|=(x!=s[i]);s[i]=x;
            }
            if(!ch)return false;
        }
    }
    bool lost(const G&g)const{
        for(U R:need)if(!win(g,R))return false;return true;
    }
    bool init(G g){
        F=g;base=g;base.add(0);
        if(g.p6())return false;
        for(int i=0;i<f;i++)if(!g.a[i])return false;
        for(U s=1;s<128;s++){U b=s&-s;dil[s]=dil[s^b]|g.a[id(b)]|b;}
        for(U l=127;l;){U c=g.comp(l);comps.push_back(c);l^=c;if(!win(g,c))need.push_back(c);}
        if(need.empty())return false;
        U eligible=0;for(int i=0;i<f;i++)if(pc(F.a[i])<d)eligible|=B(i);
        auto perms=autos(F);
        for(U x=1;x<128;x++)if(!(x&~eligible)&&pc(x)<d){
            G h=base;h.add(x|B(u));if(h.p6()||lost(h))continue;
            ms|=M(x);bool minimal=true;
            for(auto&p:perms){U y=0;EACH(i,x)y|=B(p[i]);if(y<x){minimal=false;break;}}
            if(minimal)first|=M(x);
        }
        for(V xx=ms;xx;xx&=xx-1){
            int x=iv(xx);G h=base;h.add(x|B(u));
            for(V yy=ms;yy;yy&=yy-1){
                int y=iv(yy);if(y<x)continue;
                bool cap=true;EACH(i,U(x&y))if(pc(F.a[i])+2>d)cap=false;
                if(!cap)continue;
                for(int e=0;e<2;e++){
                    if(e&&(pc(x)>4||pc(y)>4))continue;
                    G j=h;j.add(y|B(u)|(e?B(u+1):0));
                    if(!j.p6()&&!lost(j)){compat[e][x]|=M(y);compat[e][y]|=M(x);}
                }
            }
        }
        return ms!=0;
    }
};
struct Shape{
    G T;U order[d]={},nested[d]={},edges;
    bool init(G t){
        if(t.p6())return false;
        vector<int> p(d);iota(p.begin(),p.end(),0);
        stable_sort(p.begin(),p.end(),[&](int i,int j){return pc(t.a[i])>pc(t.a[j]);});
        T.n=d;edges=0;
        for(int i=0;i<d;i++){
            for(int j=0;j<d;j++)if(t.a[p[i]]&B(p[j]))T.a[i]|=B(j);
            if(pc(T.a[i])>4)return false;edges+=pc(T.a[i]);
        }
        edges/=2;
        for(auto&perm:autos(T)){
            for(int i=0;i<d;i++)if(perm[i]!=i){order[i]|=B(perm[i]);break;}
        }
        for(int i=0;i<d;i++)for(int j=0;j<d;j++)
            if(i!=j&&!(T.a[i]&~(T.a[j]|B(j))))nested[i]|=B(j);
        return true;
    }
};
V has[7],sub[128],sup[128],bymax[7];
long long nodes,leaves,ev;
set<string> uniq;
auto now(){return chrono::steady_clock::now();}
chrono::steady_clock::time_point deadline;
struct Stop{};
struct Run{
    const Seed&s;const Shape&t;
    using D=array<V,d>;
    void rec(int k,const G&g,D dom){
        if(((++nodes)&4095)==0&&now()>=deadline)throw Stop();
        if(k==d){
            if(g.comp(16383)!=16383||g.fold())return;
            ++leaves;if(two(g))return;++ev;
            auto str=canon(g,{16383});
            if(uniq.insert(str).second)cout<<"H "<<str<<endl;
            return;
        }
        V all=0;for(int i=k;i<d;i++){if(!dom[i])return;all|=dom[i];}
        for(int i=0;i<f;i++){
            for(int j=0;j<f;j++)if(i!=j&&!(g.a[i]&~(g.a[j]|B(j)))&&!(all&has[i]&~has[j]))return;
            for(int j=0;j<k;j++){
                if(g.a[i]&~(g.a[u+1+j]|B(u+1+j)))continue;
                bool ok=false;
                for(int a=k;a<d;a++)if(!(t.T.a[j]&B(a))&&(dom[a]&has[i])){ok=true;break;}
                if(!ok)return;
            }
        }
        for(U c:s.comps){
            bool ok=false;
            EACH(i,c)if((g.a[i]&~127u)||(all&has[i])){ok=true;break;}
            if(!ok)return;
        }
        V choices=dom[k];
        if(!k)choices&=s.first;
        for(;choices;choices&=choices-1){
            int x=iv(choices);
            D dd=dom;
            U sat=0;EACH(i,U(x))if(pc(g.a[i])+1==d)sat|=B(i);
            V valid=~V(0);
            EACH(i,sat)valid&=~has[i];
            bool ok=true;
            for(int j=k+1;j<d;j++){
                bool e=t.T.a[k]&B(j);
                V z=dd[j]&valid&s.compat[e][x];
                if(t.nested[k]&B(j))z&=~sup[x];
                if(t.nested[j]&B(k))z&=~sub[x];
                if(t.order[k]&B(j))z&=(~V(0)<<x);
                if(!(dd[j]=z)){ok=false;break;}
            }
            if(!ok)continue;
            G h=g;h.add(x|B(u)|((t.T.a[k]&(B(k)-1))<<(u+1)));
            if(k>=2&&(h.p6()||s.lost(h)))continue;
            rec(k+1,h,dd);
        }
    }
    void go(){
        D dom;
        for(int i=0;i<d;i++)dom[i]=s.ms&bymax[5-pc(t.T.a[i])];
        rec(0,s.base,dom);
    }
};
int main(){
    for(U x=0;x<128;x++){
        EACH(i,x)has[i]|=M(x);
        for(int k=pc(x);k<=6;k++)bymax[k]|=M(x);
        for(U y=0;y<128;y++){if(!(y&~x))sub[x]|=M(y);if(!(x&~y))sup[x]|=M(y);}
    }
    vector<Seed> seeds;vector<Shape> ts;
    for(int n;cin>>n;){G g;g.n=n;for(int i=0;i<n;i++)cin>>g.a[i];
        if(n==f){Seed s;if(s.init(g))seeds.push_back(s);}
        else{Shape t;if(t.init(g))ts.push_back(t);}
    }
    cout<<"viable F="<<seeds.size()<<" T="<<ts.size()<<endl;
    for(int edges=0;edges<=12;edges++){
        int total=0,done=0;nodes=leaves=ev=0;
        for(auto&t:ts)if(int(t.edges)==edges)total+=seeds.size();
        if(!total)continue;
        deadline=now()+chrono::seconds(17);
        try{
            for(auto&t:ts)if(int(t.edges)==edges)for(auto&s:seeds){Run{s,t}.go();++done;}
        }catch(Stop&){}
        cout<<"edges="<<edges<<" F,T completed="<<done<<"/"<<total
            <<" nodes="<<nodes<<" foldfree_leaves="<<leaves<<" evasion="<<ev
            <<" distinct_H_cumulative="<<uniq.size()<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="core14-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"search.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","search.cpp","-o","go"],cwd=w,check=True)
    data = "".join(f"{len(g)} "+" ".join(map(str,g))+"\n" for g in seeds+shapes)
    subprocess.run([str(w/"go")],input=data,text=True,cwd=w,check=True,timeout=265)
```

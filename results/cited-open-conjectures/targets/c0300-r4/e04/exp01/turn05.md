```python
import ctypes
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import networkx as nx

start = time.monotonic()
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define HAS_BOOST_PLAN 1
#endif
using namespace std;
using K=string; using E=pair<int,int>; using Ed=vector<E>; using U=unsigned;
using V=array<int,24>; using A=array<U,24>; using L=long long; using Q=pair<L,L>;
using Clock=chrono::steady_clock;
Clock::time_point beginrun,deadline;
int n,k,limit,ki; L seq,nt,sk,fast,part; map<Q,L> hist;
int(*pyplan)(int,const unsigned char*);
double secs(){return chrono::duration<double>(Clock::now()-beginrun).count();}
void ck(){if(Clock::now()>deadline)throw runtime_error("budget");}
int bit(U a){return __builtin_ctz(a);}
int pop(U a){return __builtin_popcount(a);}
E edge(int a,int b){return minmax(a,b);}
K pack(Ed es){for(auto& e:es)e=edge(e.first,e.second);sort(es.begin(),es.end());
    K s;for(auto [a,b]:es){s+=char(a);s+=char(b);}return s;}
Ed unpack(const K& s){Ed e;for(int i=0;i<int(s.size());i+=2)e.emplace_back(s[i],s[i+1]);return e;}
struct Canon{
    int m;const Ed& es;array<array<int,3>,24> nb{};K best;vector<V>* maps;
    Canon(int m,const Ed& es,vector<V>* p=nullptr):m(m),es(es),maps(p){
        V d{};for(auto [a,b]:es){nb[a][d[a]++]=b;nb[b][d[b]++]=a;}visit(V{},1);}
    void visit(V c,int t){V order{},size{};iota(order.begin(),order.begin()+m,0);
        for(;;){V sig{};for(int i=0;i<m;++i){auto u=nb[i];int a=c[u[0]],b=c[u[1]],z=c[u[2]];
            if(a>b)swap(a,b);if(b>z)swap(b,z);if(a>b)swap(a,b);
            sig[i]=((32*c[i]+a)*32+b)*32+z;}
            sort(order.begin(),order.begin()+m,[&](int a,int b){return sig[a]<sig[b];});
            int prev=-1,j=-1;size.fill(0);for(int h=0;h<m;++h){int v=order[h];
                if(sig[v]!=prev){++j;prev=sig[v];}c[v]=j;++size[j];}
            if(++j==t)break;t=j;}
        if(t==m){Ed rel;for(auto [a,b]:es)rel.emplace_back(c[a],c[b]);K s=pack(rel);
            if(best.empty()||s<best){best=s;if(maps)maps->clear();}
            if(maps&&s==best)maps->push_back(c);return;}
        int j=-1;for(int h=0;h<t;++h)if(size[h]>1&&(j<0||size[h]<size[j]))j=h;
        for(int v=0;v<m;++v)if(c[v]==j){V b=c;for(int h=0;h<m;++h)
            if(c[h]>j||(c[h]==j&&h!=v))++b[h];visit(b,t+1);}
    }
};
bool planar(int m,const K& s){
#ifdef HAS_BOOST_PLAN
    boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> g(m);
    for(auto [a,b]:unpack(s))boost::add_edge(a,b,g);
    return boost::boyer_myrvold_planarity_test(g);
#else
    int v=pyplan(m,(const unsigned char*)s.data());
    if(v<0)throw runtime_error("planarity failed");return v;
#endif
}
vector<set<K>> layers(25);
void layer(int m){if(!layers[m].empty())return;
    if(m==2){layers[2].insert(pack({{0,1},{0,1},{0,1}}));return;}
    layer(m-2);auto& good=layers[m];set<K> bad;
    int x=m-2,y=m-1,cap=max(1,(limit-m)/2);
    for(const K& p:layers[m-2]){ck();Ed e=unpack(p);int h=e.size(),d=0;
        A adj{};for(int i=0;i<h;++i){auto [a,b]=e[i];adj[a]|=1u<<b;adj[b]|=1u<<a;
            d+=(i&&e[i]==e[i-1]);}
        // Inverse of suppressing a digon.
        for(int i=0;i<h;++i){if(i&&e[i]==e[i-1])continue;
            bool multiple=i+1<h&&e[i]==e[i+1];
            if(d+1-int(multiple)>cap&&m!=4)continue;
            Ed f=e;auto [a,b]=f[i];f[i]={a,x};f.insert(f.end(),{{x,y},{x,y},{y,b}});
            good.insert(Canon(m,f).best);}
        // Inverse of contracting a triangle of a simple kernel.
        if(d<=1||m==4)for(int v=0;v<x;++v){Ed f;int a[3],deg=0;
            for(auto [u,z]:e){if(u==v)a[deg++]=z;else if(z==v)a[deg++]=u;
                else f.emplace_back(u,z);}
            if(adjacent_find(f.begin(),f.end())!=f.end())continue;
            f.insert(f.end(),{{v,a[0]},{x,a[1]},{y,a[2]},{v,x},{x,y},{y,v}});
            good.insert(Canon(m,f).best);}
        // A last open ear in a simple triangle-free cubic kernel is an edge.
        // On suppressing its ends the two new edges are simple and disjoint.
        if(d)continue;
        vector<unsigned long long> triangles;
        for(int i=0;i<h;++i){auto [a,b]=e[i];U t=adj[a]&adj[b];
            for(;t;t&=t-1){int z=bit(t);if(z<=b)continue;
                int j=lower_bound(e.begin(),e.end(),E{a,z})-e.begin();
                int l=lower_bound(e.begin(),e.end(),E{b,z})-e.begin();
                triangles.push_back((1ull<<i)|(1ull<<j)|(1ull<<l));}}
        if(triangles.size()>4)continue;
        for(int i=0;i<h;++i)for(int j=i+1;j<h;++j){auto [a,b]=e[i];auto [u,v]=e[j];
            if(a==u||a==v||b==u||b==v)continue;
            auto hit=(1ull<<i)|(1ull<<j);
            if(any_of(triangles.begin(),triangles.end(),[&](auto t){return !(t&hit);}))continue;
            Ed f=e;f[i]={a,x};f[j]={u,y};f.insert(f.end(),{{b,x},{v,y},{x,y}});
            K s=Canon(m,f).best;
            if(!good.count(s)&&!bad.count(s))(planar(m,s)?good:bad).insert(s);}
    }
    printf("KERNELS %d retained=%zu seconds=%.1f\n",m,good.size(),secs());fflush(stdout);
}
Q reduced_fraction(L a,L b){L g=gcd(a,b);return {a/g,b/g};}
struct Cycle{
    int n,g,budget;U all;const A& adj;
    U neigh(U s){return ((s<<1)&all)|(s>>(g-1))|(s>>1)|((s&1)<<(g-1));}
    bool lift(A& d,U queue){if(--budget<0)return false;
        while(queue){int v=bit(queue);queue&=queue-1;U ok=neigh(d[v]);
            for(U t=adj[v];t;t&=t-1){int u=bit(t);U a=d[u]&ok;if(!a)return false;
                if(d[u]!=a){d[u]=a;queue|=1u<<u;}}}
        int j=-1,b=100;for(int v=0;v<n;++v){int p=pop(d[v]);if(p>1&&p<b){j=v;b=p;}}
        if(j<0)return true;
        for(U t=d[j];t&&budget>=0;t&=t-1){A z=d;z[j]=t&-t;
            if(lift(z,1u<<j)){d=z;return true;}}return false;}
    bool cert(const V& cyc){A d;d.fill(all);U fix=0;
        for(int i=0;i<g;++i){int u=cyc[i];if(fix&(1u<<u)||!(adj[u]&(1u<<cyc[(i+1)%g])))
            throw runtime_error("bad odd cycle");fix|=1u<<u;d[u]=1u<<i;}
        if(!lift(d,fix))return false;
        A fiber{};V count{};for(int v=0;v<n;++v){if(pop(d[v])!=1)throw runtime_error("image");
            fiber[bit(d[v])]|=1u<<v;}
        for(int i=0;i<g;++i){U s=0;for(int j=0;j<g/2;++j)s|=fiber[(i+2*j)%g];
            for(U t=s;t;t&=t-1){int v=bit(t);if(s&adj[v])throw runtime_error("cycle cover");
                ++count[v];}}
        for(int v=0;v<n;++v)if(count[v]!=g/2)throw runtime_error("cycle marginal");
        return true;}
};
Q easy(int n,const A& adj){V cyc,depth,par,queue;depth.fill(-1);
    int h=0,t=1,x=-1,y=-1;queue[0]=0;depth[0]=0;
    while(h<t){int v=queue[h++];for(U a=adj[v];a;a&=a-1){int u=bit(a);
        if(depth[u]<0){depth[u]=depth[v]+1;par[u]=v;queue[t++]=u;}
        else if(x<0&&depth[u]==depth[v]){x=u;y=v;}}}
    if(t!=n)throw runtime_error("disconnected");if(x<0)return {2,1};
    V rev;int l=0,r=0;while(x!=y){cyc[l++]=x;rev[r++]=y;x=par[x];y=par[y];}
    cyc[l++]=x;while(r)cyc[l++]=rev[--r];
    if(l>5)for(int v=0;v<n&&l>5;++v){U s=0;for(U a=adj[v];a;a&=a-1)s|=adj[bit(a)];
        s&=~(1u<<v);for(U a=s;a;a&=a-1){int i=bit(a);U b=adj[i]&s;if(!b)continue;
            int j=bit(b);cyc={v,bit(adj[i]&adj[v]),i,j,bit(adj[j]&adj[v])};l=5;break;}}
    if(l<5||!(l&1))throw runtime_error("odd cycle length");
    Cycle c{n,l,128,(1u<<l)-1,adj};return c.cert(cyc)?Q{l,l/2}:Q{0,1};
}
void bk(const A& comp,U s,U p,U x,vector<U>& out){
    if(!(p|x)){out.push_back(s);return;}U c=p&~comp[bit(p|x)];
    while(c){U b=c&-c;c^=b;U a=comp[bit(b)];bk(comp,s|b,p&a,x&a,out);p^=b;x|=b;}}
bool scale(const vector<double>& a,vector<L>& z){
    for(int d=1;d<=10000;++d){z.clear();bool ok=true;for(double v:a){L h=llround(v*d);
        if(h<0||abs(v*d-h)>1e-6){ok=false;break;}z.push_back(h);}if(ok)return true;}return false;}
struct Cert{Q q;vector<L>w,y;L M,H;};
bool lp(int n,const vector<U>& sets,Cert& c,bool bland){
    int m=sets.size(),s=n+1;vector<double> tab((m+1)*s);auto row=[&](int i){return tab.data()+s*i;};
    vector<int>B(m),C(n);iota(C.begin(),C.end(),0);
    for(int i=0;i<m;++i){B[i]=i+n;row(i)[n]=1;for(U a=sets[i];a;a&=a-1)row(i)[bit(a)]=1;}
    double* obj=row(m);fill(obj,obj+n,-1);
    for(int it=0;;++it){if(it>(bland?12000:160))return false;int j=-1;
        for(int z=0;z<n;++z)if(obj[z]<-1e-9&&(j<0||(bland?C[z]<C[j]:obj[z]<obj[j]-1e-10)))j=z;
        if(j<0)break;int i=-1;double best=0;
        for(int z=0;z<m;++z){auto a=row(z);if(a[j]<=1e-9)continue;double t=a[n]/a[j];
            if(i<0||t<best-1e-9||(abs(t-best)<=1e-9&&B[z]<B[i])){best=t;i=z;}}
        if(i<0)return false;auto p=row(i);double div=p[j];p[j]=1;
        for(int h=0;h<=n;++h)p[h]/=div;
        for(int z=0;z<=m;++z)if(z!=i){auto a=row(z);double f=a[j];a[j]=0;if(abs(f)<1e-12)continue;
            for(int h=0;h<=n;++h)a[h]-=f*p[h];}swap(B[i],C[j]);}
    vector<double>w(n),y(m);for(int i=0;i<m;++i)if(B[i]<n)w[B[i]]=row(i)[n];
    for(int j=0;j<n;++j)if(C[j]>=n)y[C[j]-n]=obj[j];
    if(!scale(w,c.w)||!scale(y,c.y))return false;
    L M=0,T=0;array<L,24> cover{};for(int i=0;i<m;++i){L val=0;T+=c.y[i];
        for(U a=sets[i];a;a&=a-1){int v=bit(a);val+=c.w[v];cover[v]+=c.y[i];}M=max(M,val);}
    L H=*min_element(cover.begin(),cover.begin()+n);
    if(!H||!M)return false;c.M=M;c.H=H;c.q=reduced_fraction(T,H);
    return c.q==reduced_fraction(accumulate(c.w.begin(),c.w.end(),0LL),M);
}
L mwis(U s,const A& a,const vector<L>& w){if(!s)return 0;int v=bit(s);s&=s-1;
    return max(mwis(s,a,w),w[v]+mwis(s&~a[v],a,w));}
void edges(const Ed& e){for(auto [u,v]:e)printf(" %d-%d",u,v);puts("");fflush(stdout);}
void test(const Ed& e){if(!(seq%256))ck();U full=(1u<<n)-1;A a{},comp{};
    for(auto [u,v]:e){if(u==v||(a[u]&(1u<<v)))throw runtime_error("non-simple");
        a[u]|=1u<<v;a[v]|=1u<<u;}
    for(auto [u,v]:e)if(a[u]&a[v])throw runtime_error("triangle");
    for(int v=0;v<n;++v){if(pop(a[v])>3)throw runtime_error("degree");comp[v]=full^(a[v]|(1u<<v));}
    Q q=easy(n,a);
    if(q.first){++fast;}else{
        vector<U> sets;bk(comp,0,full,0,sets);int alpha=0;for(U s:sets)alpha=max(alpha,pop(s));
        if(8*alpha<3*n){if(mwis(full,a,vector<L>(n,1))!=alpha)throw runtime_error("alpha");
            printf("INDEPENDENCE COUNTEREXAMPLE alpha=%d edges",alpha);edges(e);throw runtime_error("witness");}
        if(8*alpha==3*n){++sk;++seq;++part;return;}
        Cert c;if(!lp(n,sets,c,false)&&!lp(n,sets,c,true)){
            printf("UNCERTIFIED edges");edges(e);throw runtime_error("unresolved LP");}
        for(int i=0;i<int(sets.size());++i)if(c.y[i])
            for(U t=sets[i];t;t&=t-1)if(a[bit(t)]&sets[i])throw runtime_error("bad cover");
        q=c.q;
        if(3*q.first>8*q.second){L M=mwis(full,a,c.w),W=accumulate(c.w.begin(),c.w.end(),0LL);
            if(M!=c.M||8*M>=3*W)throw runtime_error("MWIS mismatch");
            printf("FRACTIONAL COUNTEREXAMPLE n=%d alpha=%d M=%lld W=%lld chi=%lld/%lld weights",
                   n,alpha,M,W,q.first,q.second);for(L v:c.w)printf(" %lld",v);printf(" edges");
            edges(e);throw runtime_error("witness");}
    }
    ++hist[q];++nt;++seq;++part;
}
struct Expansion{
    int m;Ed b;vector<int>d,s,lo,hi;vector<vector<int>> opts,perms,closing;
    vector<array<int,3>> tri;int val[27][3],wt[27];
    Expansion(const K& key){Ed e=unpack(key);for(auto p:e){
        if(b.empty()||b.back()!=p){b.push_back(p);d.push_back(0);}++d.back();}
        m=b.size();if(k!=2&&n-k<2*(int(e.size())-m))return;
        int idx[24][24];for(auto& row:idx)fill(row,row+24,-1);
        for(int j=0;j<m;++j){auto [u,v]=b[j];idx[u][v]=idx[v][u]=j;}
        closing.resize(m);
        for(int j=0;j<m;++j){auto [u,v]=b[j];for(int z=v+1;z<k;++z){
            int a=idx[u][z],c=idx[v][z];if(a<0||c<0)continue;
            closing[max({j,a,c})].push_back(tri.size());tri.push_back({j,a,c});}}
        if(n==k){if(m==int(e.size())&&tri.empty())test(e);return;}
        if(int(tri.size())>3*(n-k))return;
        opts.resize(m);s.resize(m);lo.resize(m+1);hi.resize(m+1);
        for(int c=0;c<27;++c){val[c][0]=c/9;val[c][1]=c/3%3;val[c][2]=c%3;
            wt[c]=val[c][0]+val[c][1]+val[c][2];}
        for(int j=m-1;j>=0;--j){int l=99,h=-1;for(int c=0;c<27;++c){
            auto [u,v,z]=val[c];if((d[j]==1&&(v||z))||(d[j]==2&&z)||
                (d[j]>=2&&(u+v<2||v<u))||(d[j]==3&&z<v))continue;
            opts[j].push_back(c);l=min(l,wt[c]);h=max(h,wt[c]);}
            lo[j]=lo[j+1]+l;hi[j]=hi[j+1]+h;}
        if(n-k<lo[0]||n-k>hi[0])return;
        vector<V> maps;Canon canon(k,e,&maps);if(canon.best!=key)throw runtime_error("canonical mismatch");
        set<vector<int>> uniq;for(auto f:maps){vector<int> p;
            for(auto [u,v]:b)p.push_back(idx[f[u]][f[v]]);uniq.insert(p);}
        for(auto& p:uniq){bool id=true;for(int j=0;j<m;++j)id&=p[j]==j;if(!id)perms.push_back(p);}
        gen(0,n-k);}
    void gen(int i,int left){if(left<lo[i]||left>hi[i])return;
        if(i<m){for(int c:opts[i]){int rem=left-wt[c];if(rem<lo[i+1]||rem>hi[i+1])continue;
            s[i]=c;bool ok=true;if(c<9)for(int h:closing[i]){auto [x,y,z]=tri[h];
                if(s[x]<9&&s[y]<9&&s[z]<9){ok=false;break;}}
            if(ok)gen(i+1,rem);}return;}
        for(auto& p:perms)for(int j=0;j<m;++j){if(s[p[j]]<s[j])return;if(s[p[j]]>s[j])break;}
        Ed es;es.reserve(3*n/2);int nxt=k;for(int j=0;j<m;++j){auto [a,b2]=b[j];
            for(int z=0;z<d[j];++z){int u=a;for(int h=0;h<val[s[j]][z];++h){
                es.emplace_back(u,nxt);u=nxt++;}es.emplace_back(u,b2);}}
        if(nxt!=n)throw runtime_error("order");test(es);}
};
void status(const char* type){printf("%s n=%d k=%d kernel-index=%d kernel-layer-tested=%lld total=%lld non-tight=%lld tight=%lld cycle-cert=%lld seconds=%.1f histogram=",
 type,n,k,ki,part,seq,nt,sk,fast,secs());
 for(auto [q,z]:hist)printf("%lld/%lld:%lld ",q.first,q.second,z);puts("");fflush(stdout);}
extern "C" int run(int seconds,int(*cb)(int,const unsigned char*)){
    pyplan=cb;beginrun=Clock::now();deadline=beginrun+chrono::seconds(seconds);limit=24;
    try{for(int target:{16,20,21,22,23,24}){n=target;seq=nt=sk=fast=0;hist.clear();
        for(k=2;k<=n;k+=2){part=ki=0;layer(k);for(auto& key:layers[k]){ck();Expansion e(key);++ki;}
            if(n>=20&&k>=8)status("FINISHED-K");}
        status("EXHAUSTED");if(n==16){
            map<Q,L> expected={{{2,1},3036},{{5,2},51180},{{7,3},7358},{{8,3},113},
                {{9,4},926},{{11,5},94},{{12,5},67},{{13,5},21},{{13,6},2},
                {{16,7},1},{{18,7},5},{{28,11},3},{{41,16},1}};
            if(nt!=62807||sk!=5||hist!=expected)throw runtime_error("order-16 regression");}}
    }catch(const exception& e){printf("STOP %s\n",e.what());status("PARTIAL");return 1;}return 0;
}
'''
with tempfile.TemporaryDirectory(prefix="htlp5_") as tmp:
    path = Path(tmp)
    (path/"lp.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-shared", "-fPIC", str(path/"lp.cpp"), "-o", str(path/"lp.so")],
                   check=True)
    Ptr = ctypes.POINTER(ctypes.c_ubyte)
    CB = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_int, Ptr)
    @CB
    def plan(n, p):
        try:
            a = bytes(p[:3*n])
            return int(nx.check_planarity(nx.Graph(zip(a[::2],a[1::2])))[0])
        except Exception as exc:
            print("Planarity error:", repr(exc), flush=True)
            return -1
    lib = ctypes.CDLL(os.fspath(path/"lp.so"))
    lib.run.argtypes = [ctypes.c_int, CB]
    lib.run(max(1, int(286 - (time.monotonic()-start))), plan)
```

```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,8>; using H=array<int,45>; using U=array<int8_t,21>; using B=uint64_t;
struct T{B a=0,b=0;};
T operator&(T x,T y){return{x.a&y.a,x.b&y.b};}
bool nz(T x){return x.a||x.b;}
void put(T& x,int q){(q<64?x.a:x.b)|=B(1)<<(q%64);}
int wt(T x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
int ix(int i,int j){return j*(j+1)/2+i;}
int sz(P p){return accumulate(p.begin(),p.end(),0);}
P add(P p,P v){for(int i=0;i<8;i++)p[i]+=v[i];return p;}
P det(P p,int t){for(int&x:p)x+=t;return p;}
U neg(U u){for(auto&x:u)x=-x;return u;}
array<array<int,4>,84>D,E;
void init(){
    int k=0;
    for(int j=2;j<=8;j++)for(int i=1;i<j;i++)
        D[k++]={ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        D[k++]={ix(i-1,j),ix(i,j),ix(i-1,j-1),ix(i,j+1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        D[k++]={ix(i,j),ix(i,j+1),ix(i-1,j),ix(i+1,j+1)};
    int id[45]{};k=0;
    for(int j=2;j<=7;j++)for(int i=1;i<j;i++)id[ix(i,j)]=++k;
    for(int q=0;q<84;q++)for(int i=0;i<4;i++)E[q][i]=id[D[q][i]];
}
int sl(const H&h,int q){auto [a,b,c,d]=D[q];return h[a]+h[b]-h[c]-h[d];}
H lift(U u){H h{};int k=0;for(int j=2;j<=7;j++)for(int i=1;i<j;i++)h[ix(i,j)]=u[k++];return h;}
struct LR{
    P l,m;int a[9][9]{},used[9][9]{},cap[9][9]{},suf[9][10]{},len[9]{};
    int ct,lim;bool save;H h[2];
    void row(int r){
        if(r==9){
            if(save && ct<2){auto&v=h[ct];v[0]=0;
                for(int j=1;j<=8;j++)for(int i=0;i<=j;i++)
                    v[ix(i,j)]=v[ix(min(i,j-1),j-1)]+l[j-1]+a[j][i];}
            ct++;return;
        }
        suf[r][r+1]=0;
        for(int k=r;k>=1;k--){int z=m[k-1]-used[r-1][k];
            if(k>1)z=min(z,used[r-1][k-1]-used[r-1][k]);
            cap[r][k]=z;suf[r][k]=z+suf[r][k+1];}
        if(suf[r][1]>=len[r])letter(r,1,0);
    }
    void letter(int r,int k,int prev){
        if(k>r){for(int t=1;t<=r;t++)used[r][t]=used[r-1][t]+a[r][t]-a[r][t-1];
            row(r+1);return;}
        int lo=max(prev,len[r]-suf[r][k+1]),hi=min(len[r],prev+cap[r][k]);
        if(r>1)hi=min(hi,l[r-2]-l[r-1]+a[r-1][k-1]);
        for(int v=lo;v<=hi && ct<lim;v++){a[r][k]=v;letter(r,k+1,v);}
    }
    int run(P L,P M,P N,int limit,bool keep=false){
        l=L;m=M;ct=0;lim=limit;save=keep;
        if(sz(l)+sz(m)!=sz(N))return 0;
        for(int i=0;i<8;i++){len[i+1]=N[i]-l[i];
            if(len[i+1]<0 || len[i+1]>m[0] || N[i]<m[i] || N[i]-m[i]>l[0])return 0;}
        row(1);return ct;
    }
};
vector<P> ps;
void gen(P&p,int i,int hi){
    if(i==7){ps.push_back(p);return;}
    for(int v=0;v<=hi;v++){p[i]=v;gen(p,i+1,v);}
}
struct Rec{int i,j,k,t;T mid,ends;};
struct Move{U u;T n;int w;};
struct Tab{
    B m[11][256]{};
    void insert(int k,T x){
        for(int j=0;j<11;j++){int b=255&(j<8?(x.a>>(8*j)):(x.b>>(8*(j-8))));
            if(b)for(int z=1;z<256;z++)if(z&b)m[j][z]|=B(1)<<k;}
    }
    B block(T x)const{
        B a=x.a,b=x.b;
        return m[0][(uint8_t)a]|m[1][(uint8_t)(a>>8)]|m[2][(uint8_t)(a>>16)]|
               m[3][(uint8_t)(a>>24)]|m[4][(uint8_t)(a>>32)]|m[5][(uint8_t)(a>>40)]|
               m[6][(uint8_t)(a>>48)]|m[7][(uint8_t)(a>>56)]|
               m[8][(uint8_t)b]|m[9][(uint8_t)(b>>8)]|m[10][(uint8_t)(b>>16)];
    }
};
struct Entry{T t;int i,j;unsigned mult;};
struct Graph{
    struct Rule{int ca,bd,cb,ad,da,bc,db,ac;};
    struct Tri{int ab,ba,bc,cb,ac,ca;};
    unsigned adj[22]{};array<Rule,84>rules;vector<Tri>tri;
    int id(int a,int b){return 22*a+b;}
    Graph(){
        for(int q=0;q<84;q++){auto [a,b,c,d]=E[q];
            rules[q]={id(c,a),id(b,d),id(c,b),id(a,d),id(d,a),id(b,c),id(d,b),id(a,c)};
            for(int i:{a,b})for(int j:{c,d})if(i!=j){adj[i]|=1u<<j;adj[j]|=1u<<i;}
        }
        unsigned live=(1u<<22)-1;
        while(live){
            int best=-1,n=99;
            for(int i=0;i<22;i++)if((live>>i)&1){
                int z=__builtin_popcount(adj[i]&live);if(z<n){best=i;n=z;}}
            live^=1u<<best;unsigned ns=adj[best]&live;
            for(int i=0;i<22;i++)if((ns>>i)&1)adj[i]|=ns&~(1u<<i);
        }
        for(int a=0;a<22;a++)for(int b=a+1;b<22;b++)if((adj[a]>>b)&1)
            for(int c=b+1;c<22;c++)if((adj[a]&adj[b])&(1u<<c))
                tri.push_back({id(a,b),id(b,a),id(b,c),id(c,b),id(a,c),id(c,a)});
    }
    vector<pair<int,int>> targets(U u){
        int v[22]{},par[22];for(int i=0;i<21;i++)v[i+1]=u[i];
        iota(par,par+22,0);auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
        vector<pair<int,int>> out;
        for(int i=0;i<22;i++)for(int j=0;j<i;j++)
            if(((adj[i]>>j)&1) && v[i]==v[j] && root(i)!=root(j)){
                par[root(i)]=root(j);out.emplace_back(id(i,j),id(j,i));}
        if(out.size()!=20)out.clear();return out;
    }
    B lines(const Entry* e,int n,const vector<pair<int,int>>& test){
        if(test.empty())return 0;
        B t[84]{},g[484]{},old[484],all=n==64?~B(0):(B(1)<<n)-1;
        for(int j=0;j<n;j++){
            for(B a=e[j].t.a;a;a&=a-1)t[__builtin_ctzll(a)]|=B(1)<<j;
            for(B b=e[j].t.b;b;b&=b-1)t[64+__builtin_ctzll(b)]|=B(1)<<j;
        }
        for(int i=0;i<22;i++)g[23*i]=all;
        for(int q=0;q<84;q++){auto [a,b,c,d]=E[q];if(a==b&&c==d)g[id(a,c)]|=t[q];}
        for(;;){
            memcpy(old,g,sizeof(g));
            for(int q=0;q<84;q++){auto r=rules[q];B m=t[q];
                g[r.bd]|=m&g[r.ca];g[r.ad]|=m&g[r.cb];
                g[r.bc]|=m&g[r.da];g[r.ac]|=m&g[r.db];}
            for(auto r:tri){
                g[r.ac]|=g[r.ab]&g[r.bc];g[r.ca]|=g[r.cb]&g[r.ba];
                g[r.ab]|=g[r.ac]&g[r.cb];g[r.ba]|=g[r.bc]&g[r.ca];
                g[r.bc]|=g[r.ba]&g[r.ac];g[r.cb]|=g[r.ca]&g[r.ab];}
            B proof=all;for(auto [ab,ba]:test)proof&=g[ab]&g[ba];
            if(proof==all||!memcmp(old,g,sizeof(g)))return proof;
        }
    }
};
void pp(P p){cout<<"(";for(int i=0;i<8;i++)cout<<(i?",":"")<<p[i];cout<<")";}
void internal(H h){cout<<"(";int k=0;for(int j=2;j<=7;j++)for(int i=1;i<j;i++)
    cout<<(k++?",":"")<<h[ix(i,j)];cout<<")";}
int main(){
    init();Graph graph;P p{};gen(p,0,4);vector<int>s;for(P v:ps)s.push_back(sz(v));
    static int sid[330][330];map<P,int> ids;
    for(int i=0;i<330;i++)for(int j=0;j<330;j++){
        auto it=ids.emplace(add(ps[i],ps[j]),ids.size()).first;sid[i][j]=it->second;}
    assert(ids.size()<8192);
    LR lr;map<U,vector<Rec>>groups;int nc=0;
    for(int i=0;i<330;i++)for(int j=0;j<330;j++)for(int k=0;k<330;k++){
        int z=s[i]+s[j]-s[k];
        if(z<0||z%8||z/8>min(ps[i][0],ps[j][0]))continue;
        if(lr.run(ps[i],ps[j],det(ps[k],z/8),3,true)!=2)continue;
        H x=lr.h[0],y=lr.h[1];if(y<x)swap(x,y);
        U u;int f=0;for(int r=2;r<=7;r++)for(int b=1;b<r;b++)u[f++]=y[ix(b,r)]-x[ix(b,r)];
        Rec rec{i,j,k,z/8,{},{}};
        for(int q=0;q<84;q++){int a=sl(x,q),b=sl(y,q);assert(min(a,b)>=0);
            if(a+b==0)put(rec.mid,q);if(a!=b && !min(a,b))put(rec.ends,q);}
        groups[u].push_back(rec);nc++;
    }
    assert(nc==439244 && groups.size()==1563);
    map<U,int> vs;for(auto&[u,rs]:groups)vs[u]=vs[neg(u)]=1;
    for(int i=0;i<21;i++)for(int j=i;j<21;j++){U u{};u[i]=u[j]=1;vs[u]=vs[neg(u)]=1;}
    vector<Move> moves;
    for(auto&[u,dummy]:vs){
        H h=lift(u);T t;bool ok=true;int w=0;for(auto x:u)w+=abs(x);
        for(int q=0;q<84;q++){int z=sl(h,q);if(z< -1){ok=false;break;}if(z<0)put(t,q);}
        if(ok)moves.push_back({u,t,w});}
    sort(moves.begin(),moves.end(),[](auto&x,auto&y){return make_tuple(x.w!=1,wt(x.n),x.w,x.u)
                                                             <make_tuple(y.w!=1,wt(y.n),y.w,y.u);});
    int nm=moves.size(),nb=(nm+63)/64;vector<Tab> tabs(nb);
    for(int k=0;k<nm;k++)tabs[k/64].insert(k%64,moves[k].n);
    B pairs=0,distinct=0,byspread[9]{},byopen[9]{};
    tuple<int,int,int> best{-1,-1,0};Rec ex{},ey{};
    for(auto&[u,rs]:groups){
        U rev=neg(u);vector<B> elig(nb);auto test=graph.targets(u);
        if(test.empty())continue;
        for(int k=0;k<nm;k++)if(moves[k].u!=u&&moves[k].u!=rev)elig[k/64]|=B(1)<<(k%64);
        H h=lift(u);T pos,minus;
        for(int q=0;q<84;q++){int z=sl(h,q);if(z>0)put(pos,q);if(z<0)put(minus,q);}
        vector<Entry> ents;unordered_map<B,unsigned> dedup;
        int n=rs.size(),support=0;for(int v:u)support+=(v!=0);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            auto&x=rs[i];auto&y=rs[j];T stops=x.ends&y.ends;
            // Demand a tight rhombus at EACH actual endpoint, with strictly
            // negative derivative upon moving beyond it, even by epsilon.
            if(!nz(stops&pos)||!nz(stops&minus))continue;
            T t=x.mid&y.mid;
            int k=0;while(k<nb&&!(elig[k]&~tabs[k].block(t)))k++;if(k<nb)continue;
            B key=(B(sid[x.i][y.i])<<26)|(B(sid[x.j][y.j])<<13)|sid[x.k][y.k];
            auto [it,ok]=dedup.emplace(key,ents.size());
            if(ok)ents.push_back({t,i,j,1});else ents[it->second].mult++;
        }
        for(size_t off=0;off<ents.size();off+=64){
            int len=min<size_t>(64,ents.size()-off);B line=graph.lines(&ents[off],len,test);
            for(;line;line&=line-1){
                auto&e=ents[off+__builtin_ctzll(line)];auto&x=rs[e.i];auto&y=rs[e.j];
                pairs+=e.mult;distinct++;
                int a=ps[x.i][0]+ps[y.i][0],b=ps[x.j][0]+ps[y.j][0],c=ps[x.k][0]+ps[y.k][0];
                int hi=max({a,b,c}),lo=min({a,b,c});byspread[hi]++;
                if(lo>=3)byopen[hi]++;
                auto score=make_tuple(lo,support,-(s[x.i]+s[x.j]+s[y.i]+s[y.j]));
                if(score>best){best=score;ex=x;ey=y;}
            }
        }
    }
    cout<<"exact closed segments, matched pairs "<<pairs<<", distinct ordered sums "<<distinct<<"\n";
    for(int k=0;k<=8;k++)if(byspread[k])cout<<"max spread "<<k<<" distinct "<<byspread[k]
        <<" of which all spreads >=3: "<<byopen[k]<<"\n";
    H low{};U dir{};
    for(auto z:{ex,ey}){
        P l=ps[z.i],m=ps[z.j],v=det(ps[z.k],z.t);cout<<"summand ";pp(l);pp(m);pp(v);
        assert(lr.run(l,m,v,100,true)==2);H x=lr.h[0],y=lr.h[1];if(y<x)swap(x,y);
        cout<<" lower internal ";internal(x);cout<<"\n";
        for(int i=0;i<45;i++)low[i]+=x[i];
        int k=0;for(int j=2;j<=7;j++)for(int i=1;i<j;i++)dir[k++]=y[ix(i,j)]-x[ix(i,j)];
    }
    P l=add(ps[ex.i],ps[ey.i]),m=add(ps[ex.j],ps[ey.j]),v=det(add(ps[ex.k],ps[ey.k]),ex.t+ey.t);
    cout<<"sum ";pp(l);pp(m);pp(v);cout<<"\nlow ";internal(low);cout<<" U ";internal(lift(dir));
    cout<<"\nscales 1,2,3: ";cout<<lr.run(l,m,v,1000)<<" "<<lr.run(add(l,l),add(m,m),add(v,v),1000)<<" "
        <<lr.run(add(l,add(l,l)),add(m,add(m,m)),add(v,add(v,v)),1000)<<"\n";
    assert(pairs==39916326);
}
'''
cc = shutil.which("c++") or shutil.which("g++")
with TemporaryDirectory() as td:
    w = Path(td)
    (w/"audit.cpp").write_text(src)
    subprocess.run([cc,"-O3","-std=c++17","audit.cpp","-o","audit"],cwd=w,check=True)
    subprocess.run([str(w/"audit")],cwd=w,check=True)
```

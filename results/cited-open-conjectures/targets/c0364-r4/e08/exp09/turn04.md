```python
import pathlib, shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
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
T operator&(T x,T y){return {x.a&y.a,x.b&y.b};}
T operator|(T x,T y){return {x.a|y.a,x.b|y.b};}
bool nz(T x){return x.a||x.b;}
bool bit(T x,int k){return ((k<64?x.a:x.b)>>(k%64))&1;}
void put(T&x,int k){(k<64?x.a:x.b)|=B(1)<<(k%64);}
int wt(T x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
int ix(int i,int j){return j*(j+1)/2+i;}
P add(P x,P y){for(int j=0;j<8;j++)x[j]+=y[j];return x;}
int sz(P x){return accumulate(x.begin(),x.end(),0);}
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
    for(int q=0;q<84;q++)for(int j=0;j<4;j++)E[q][j]=id[D[q][j]];
}
int sl(const H&h,int q){auto [a,b,c,d]=D[q];return h[a]+h[b]-h[c]-h[d];}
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
U neg(U u){for(auto&x:u)x=-x;return u;}
H lift(U u){H h{};int k=0;for(int j=2;j<=7;j++)for(int i=1;i<j;i++)h[ix(i,j)]=u[k++];return h;}
struct Rec{int i,j,k,det; T t,zero,near;};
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
    unsigned adj[22]{};array<Rule,84> rules;vector<Tri> tri;
    int idx(int a,int b){return 22*a+b;}
    Graph(){
        for(int q=0;q<84;q++){
            auto [a,b,c,d]=E[q];
            rules[q]={idx(c,a),idx(b,d),idx(c,b),idx(a,d),idx(d,a),idx(b,c),idx(d,b),idx(a,c)};
            for(int i:{a,b})for(int j:{c,d})if(i!=j){adj[i]|=1u<<j;adj[j]|=1u<<i;}
            if(a==b && c==d)assert(a==c || (adj[a]&(1u<<c)));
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
                tri.push_back({idx(a,b),idx(b,a),idx(b,c),idx(c,b),idx(a,c),idx(c,a)});
    }
    vector<pair<int,int>> targets(U u){
        int v[22]{},par[22];for(int i=0;i<21;i++)v[i+1]=u[i];
        iota(par,par+22,0);auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
        vector<pair<int,int>> out;
        for(int i=0;i<22;i++)for(int j=0;j<i;j++)
            if(((adj[i]>>j)&1) && v[i]==v[j] && root(i)!=root(j)){
                par[root(i)]=root(j);out.emplace_back(idx(i,j),idx(j,i));}
        if(out.size()!=20)out.clear();return out;
    }
    // A bit is a separate pair. g[22*a+b] proves x_a >= x_b for
    // every feasible tangent direction of that pair, with x_0=0.
    B lines(const Entry* e,int n,const vector<pair<int,int>>& test){
        if(test.empty())return 0;
        B t[84]{},g[484]{},old[484],all=n==64?~B(0):(B(1)<<n)-1;
        for(int j=0;j<n;j++){
            for(B a=e[j].t.a;a;a&=a-1)t[__builtin_ctzll(a)]|=B(1)<<j;
            for(B b=e[j].t.b;b;b&=b-1)t[64+__builtin_ctzll(b)]|=B(1)<<j;
        }
        for(int i=0;i<22;i++)g[23*i]=all;
        for(int q=0;q<84;q++){auto [a,b,c,d]=E[q];if(a==b&&c==d)g[idx(a,c)]|=t[q];}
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
            if(proof==all || !memcmp(old,g,sizeof(g)))return proof;
        }
    }
};
int scalar(T t){
    unsigned g[22],old[22];for(int i=0;i<22;i++)g[i]=1u<<i;
    do{
        copy(g,g+22,old);
        for(int k=0;k<22;k++)for(int i=0;i<22;i++)if((g[i]>>k)&1)g[i]|=g[k];
        for(int q=0;q<84;q++)if(bit(t,q)){auto [a,b,c,d]=E[q];
            if((g[c]>>a)&1)g[b]|=1u<<d;
            if((g[c]>>b)&1)g[a]|=1u<<d;
            if((g[d]>>a)&1)g[b]|=1u<<c;
            if((g[d]>>b)&1)g[a]|=1u<<c;
            if(a==b&&c==d)g[a]|=1u<<c;}
    }while(!equal(g,g+22,old));
    int cl[22],n=0;
    for(int i=0;i<22;i++){int j=0;while(j<i&&(!((g[i]>>j)&1)||!((g[j]>>i)&1)))j++;
        cl[i]=j==i?n++:cl[j];}
    if(n!=3)return n-1;
    int side=0;
    for(int q=0;q<84;q++)if(bit(t,q)){
        int c[3]{};for(int j=0;j<4;j++)c[cl[E[q][j]]]+=j<2?1:-1;
        int z=c[1]?c[1]:c[2];
        if(z){z=z>0?1:-1;if(side==-z)return 1;side=z;}
    }
    return side?2:-2;
}
void pp(P x){for(int a:x)cout<<a<<",";cout<<" ";}
int main(int argc,char**argv){
    int begin=argc>1?atoi(argv[1]):0;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    init();Graph graph;P p{};gen(p,0,4);assert(ps.size()==330);
    vector<int>s;for(P v:ps)s.push_back(sz(v));
    static int sid[330][330];map<P,int> ids;
    for(int i=0;i<330;i++)for(int j=0;j<330;j++){
        P v=add(ps[i],ps[j]);auto it=ids.emplace(v,ids.size()).first;sid[i][j]=it->second;}
    assert(ids.size()<8192);
    LR lr;map<U,vector<Rec>> groups;int nc=0,maxdu=0;
    for(int i=0;i<330;i++)for(int j=0;j<330;j++)for(int k=0;k<330;k++){
        int z=s[i]+s[j]-s[k];
        if(z<0 || z%8 || z/8>min(ps[i][0],ps[j][0]))continue;
        P v=ps[k];for(int&a:v)a+=z/8;
        if(lr.run(ps[i],ps[j],v,3,true)!=2)continue;
        H x=lr.h[0],y=lr.h[1];if(y<x)swap(x,y);
        U u;int f=0;for(int r=2;r<=7;r++)for(int b=1;b<r;b++)u[f++]=y[ix(b,r)]-x[ix(b,r)];
        Rec rec{i,j,k,z/8,{},{},{}};
        for(int q=0;q<84;q++){int a=sl(x,q),b=sl(y,q),k=abs(a-b),lo=min(a,b);assert(lo>=0);
            if(a+b==0)put(rec.t,q);if(k && !lo)put(rec.zero,q);
            if(lo<k)put(rec.near,q);maxdu=max(maxdu,k);}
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
    cout<<"catalog "<<nc<<" moves "<<nm<<" maximum |DU| "<<maxdu<<" seconds "<<sec()<<endl;
    int gi=0,shown=0;
    B total=0,fourMove=0,fourAx=0,compact=0,bitLine=0,scalarLine=0,lrFour=0,two=0,hard=0;
    for(auto&[u,rs]:groups){
        if(gi<begin){gi++;continue;}
        U rev=neg(u);vector<B> elig(nb);auto test=graph.targets(u);
        for(int k=0;k<nm;k++)if(moves[k].u!=u&&moves[k].u!=rev)elig[k/64]|=B(1)<<(k%64);
        H h=lift(u);T pos,negm;int md=0;
        for(int q=0;q<84;q++){int z=sl(h,q);if(z>0)put(pos,q);if(z<0)put(negm,q);md=max(md,abs(z));}
        vector<Entry> ents;unordered_map<B,unsigned> dedup;
        int n=rs.size();
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            auto&x=rs[i];auto&y=rs[j];T t=x.t&y.t;total++;
            int k=0;while(k<nb && !(elig[k]&~tabs[k].block(t)))k++;
            if(k<nb){fourMove++;continue;}
            if(md<=2){
                T fail=(x.zero&y.near)|(x.near&y.zero);
                if(!nz(fail&pos) || !nz(fail&negm)){fourAx++;continue;}
            }
            B key=(B(sid[x.i][y.i])<<26)|(B(sid[x.j][y.j])<<13)|sid[x.k][y.k];
            auto [it,ok]=dedup.emplace(key,ents.size());
            if(ok)ents.push_back({t,i,j,1});else ents[it->second].mult++;
        }
        compact+=ents.size();
        for(size_t off=0;off<ents.size();off+=64){
            int len=min<size_t>(64,ents.size()-off);B line=graph.lines(&ents[off],len,test);
            for(int b=0;b<len;b++){
                auto&e=ents[off+b];B mult=e.mult;
                if(((line>>b)&1) && md<=2){bitLine+=mult;continue;}
                auto&x=rs[e.i];auto&y=rs[e.j];
                P l=add(ps[x.i],ps[y.i]),m=add(ps[x.j],ps[y.j]),v=add(ps[x.k],ps[y.k]);
                for(int&a:v)a+=x.det+y.det;
                int ct=lr.run(l,m,v,2147483647);assert(ct>=3);
                if(ct>3){lrFour+=mult;continue;}
                int dim=((line>>b)&1)?1:scalar(e.t);
                if(dim==1)scalarLine+=mult;
                else if(dim==2)two+=mult;
                else{
                    hard+=mult;
                    if(shown++<10){cout<<"HARD "<<dim<<" summed ";pp(l);pp(m);pp(v);
                        cout<<" mask "<<e.t.a<<" "<<e.t.b<<" summands ";
                        pp(ps[x.i]);pp(ps[x.j]);pp(ps[x.k]);cout<<x.det<<" / ";
                        pp(ps[y.i]);pp(ps[y.j]);pp(ps[y.k]);cout<<y.det<<endl;}
                }
            }
        }
        gi++;if(sec()>245)break;
    }
    assert(total==fourMove+fourAx+bitLine+scalarLine+lrFour+two+hard);
    cout<<"groups ["<<begin<<","<<gi<<") of 1563; matched pairs "<<total
        <<"\nfourth by off-line move "<<fourMove<<"; fourth along U "<<fourAx
        <<"; remaining distinct (U,summed boundary) "<<compact
        <<"\nbase three and line by bit proof "<<bitLine<<"; by exact count and scalar proof "<<scalarLine
        <<"; fourth by exhaustive LR "<<lrFour<<"; base three half-plane "<<two
        <<"; base three unresolved "<<hard<<"; seconds "<<sec()<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++")
with tempfile.TemporaryDirectory() as td:
    w = pathlib.Path(td)
    (w/"search.cpp").write_text(src)
    subprocess.run([cc,"-O3","-std=c++17","search.cpp","-o","search"],cwd=w,check=True)
    subprocess.run([str(w/"search"),"0"],cwd=w,check=True)
```

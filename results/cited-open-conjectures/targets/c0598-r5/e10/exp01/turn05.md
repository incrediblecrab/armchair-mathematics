```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# One-point consistency: if x occurs, all openings must work on the
# refined seed H+x. Project its losing states (C,x) back onto H.
# A private witness may also be exchanged for any other private witness
# of the same q; no assumption about extremality of the seed is used.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Ht=vector<int>;
using W=uint64_t;
using Row=vector<W>;
using Clock=chrono::steady_clock;
auto beg=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-beg).count();}
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
int cnt(const Row&r){int t=0;for(W x:r)t+=__builtin_popcountll(x);return t;}
bool has(const Row&r,int i){return (r[i/64]>>(i%64))&1;}
void put(Row&r,int i){r[i/64]|=W(1)<<(i%64);}
void del(Row&r,int i){r[i/64]&=~(W(1)<<(i%64));}
int proj(int m,int S){int a=0,b=1;while(S){int x=S&-S;S-=x;if(m&x)a|=b;b*=2;}return a;}
int dep(int m,int S){int a=0;while(S){int x=S&-S;S-=x;if(m&1)a|=x;m/=2;}return a;}
void edge(Ht&h,int i,int j){h[i]|=1<<j;h[j]|=1<<i;}
int ecode(const Ht&h,int S){
    int e=0,b=1;
    while(S){int i=lo(S);S&=S-1;for(int J=S;J;J&=J-1){if(h[i]&(J&-J))e|=b;b*=2;}}
    return e;
}
Ht add(Ht h,int m){int n=h.size();h.push_back(0);for(int z=m;z;z&=z-1)edge(h,n,lo(z));return h;}
bool p6(const Ht&h,int i,int free,int l){
    if(l==6)return true;
    for(int z=free&h[i];z;z&=z-1)
        if(p6(h,lo(z),free&~h[i]&~(1<<i),l+1))return true;
    return false;
}
bool ok(const Ht&h){for(int i=0;i<(int)h.size();i++)if(p6(h,i,((1<<h.size())-1)^(1<<i),1))return false;return true;}
vector<int> bad1[1024];
int bad2[64][16]={};
int sh[4][2]={{0,1},{2,3},{2,4},{3,4}};
Ht seed(int s,int p){
    Ht h(10);
    for(int i=0;i<5;i++){edge(h,i,i+5);if(i<2)for(int j=2;j<5;j++)edge(h,i,j);}
    for(int i=0;i<4;i++)if(s&(1<<i))edge(h,sh[i][0],sh[i][1]);
    int b=1;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b*=2)if(p&b)edge(h,i+5,j+5);
    return h;
}
vector<int> canon(16384);
bool alive[16384];
int swapcode(int p,int q,int m){
    int b=1;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b*=2)if(i==q||j==q){
        if(m&(1<<(5+(i==q?j:i))))p|=b;else p&=~b;
    }
    return p;
}
// For H a seed or a one-point extension, enumerate every private-witness
// selection using named vertices and, optionally, one vertex of mask m.
bool witnesses(const Ht&h,int s,int p,int m=-1){
    int n=h.size();
    vector<int> xs;
    if(n==11 && pc(h[10]&31)==1)xs.push_back(10);
    if(m>=0 && pc(m&31)==1)xs.push_back(n);
    for(int subset=1;subset<(1<<(int)xs.size());subset++){
        array<int,5>a={5,6,7,8,9};bool distinct=true;
        for(int j=0;j<(int)xs.size();j++)if(subset&(1<<j)){
            int v=xs[j],q=lo((v==n?m:h[v])&31);
            if(a[q]!=q+5){distinct=false;break;}a[q]=v;
        }
        if(!distinct)continue;
        int b=1,pp=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b*=2){
            int u=a[i],v=a[j];if(u<v)swap(u,v);
            if((u==n?m:h[u])&(1<<v))pp|=b;
        }
        if(!alive[canon[s*1024+pp]])return false;
    }
    return true;
}
vector<int> types(const Ht&h,int s,int p,const vector<int>*base=nullptr){
    int n=h.size(),M=1<<n;
    vector<char> t(M);
    if(base){for(int m:*base)t[m]=t[m+M/2]=1;}
    else for(int m=0;m<M;m++)t[m]=bool(m&31);
    for(int S=1;S<M;S++)if(pc(S)==5 && (!base||(S&M/2))){
        int e=ecode(h,S),free=(M-1)^S;
        for(int a:bad1[e]){
            int fixed=dep(a,S);
            for(int z=free;;z=(z-1)&free){t[fixed|z]=0;if(!z)break;}
        }
    }
    vector<int> u;for(int m=0;m<M;m++)if(t[m]&&witnesses(h,s,p,m))u.push_back(m);
    return u;
}
bool bic4(const Ht&h,int S){
    for(int a=(S-1)&S;a;a=(a-1)&S){
        int b=S^a;bool good=true;
        for(int z=a;z;z&=z-1)if((h[lo(z)]&b)!=b){good=false;break;}
        if(good)return true;
    }
    return false;
}
bool forced4(const Ht&h,const vector<int>&u){
    int n=h.size(),M=1<<n;
    for(int S=1;S<M;S++)if(pc(S)==4){
        int d=S;for(int z=S;z;z&=z-1)d|=h[lo(z)];
        if(d!=M-1||!bic4(h,S))continue;
        bool witness=false;for(int m:u)if(!(m&S)){witness=true;break;}
        if(!witness)return true;
    }
    return false;
}
struct Game{
    Ht h;vector<int> u,idx,id;
    vector<array<int,3>> cc;
    vector<Row> N,T;
    vector<vector<int>> dst;
    int n,V,L;
    int ix(int a,int b,int c)const{return id[(a*16+b)*16+c];}
    Game(const Ht&H,const vector<int>&U):h(H),u(U),idx(1<<H.size(),-1),id(4096,-1){
        n=h.size();V=n+u.size();L=(V+63)/64;N.assign(V,Row(L));
        for(int i=0;i<n;i++)for(int z=h[i]|(1<<i);z;z&=z-1)put(N[i],lo(z));
        Row outside(L);
        for(int j=n;j<V;j++){int m=u[j-n];idx[m]=j;put(outside,j);
            for(int z=m;z;z&=z-1)put(N[lo(z)],j);
        }
        for(int j=n;j<V;j++){N[j]=outside;N[j][0]|=u[j-n];}
        for(int S=1;S<(1<<n);S++)if(pc(S)==4){
            int e=ecode(h,S);bool any=false;for(int g:bad2[e])any|=bool(g);if(!any)continue;
            array<vector<int>,16> groups;array<Row,16> rs;
            for(auto&r:rs)r.assign(L,0);
            for(int j=n;j<V;j++){int a=proj(u[j-n],S);groups[a].push_back(j);put(rs[a],j);}
            for(int a=0;a<16;a++)if(bad2[e][a]&&!groups[a].empty()){
                Row ban(L);for(int z=bad2[e][a];z;z&=z-1)
                    for(int k=0;k<L;k++)ban[k]|=rs[lo(z)][k];
                for(int j:groups[a])for(int k=0;k<L;k++)N[j][k]&=~ban[k];
            }
        }
        for(int j=n;j<V;j++)assert(has(N[j],j)); // passing
        for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
            id[(a*16+b)*16+c]=cc.size();cc.push_back({a,b,c});
            Row r(L);for(int k=0;k<L;k++)r[k]=~(N[a][k]|N[b][k]|N[c][k]);
            if(V%64)r.back()&=(W(1)<<(V%64))-1;
            T.push_back(r);
        }
        vector<int> marks(cc.size(),-1);
        for(int z=0;z<(int)cc.size();z++){
            auto [a,b,c]=cc[z];dst.emplace_back();
            for(int x=h[a]|(1<<a);x;x&=x-1)
            for(int y=h[b]|(1<<b);y;y&=y-1)
            for(int w=h[c]|(1<<c);w;w&=w-1){
                int i=lo(x),j=lo(y),k=lo(w);
                if(i>j)swap(i,j);if(j>k)swap(j,k);if(i>j)swap(i,j);
                int t=ix(i,j,k);if(marks[t]!=z){marks[t]=z;dst.back().push_back(t);}
            }
        }
    }
    bool solve(){
        vector<Row>D=T;
        while(true){
            bool change=false;
            for(int i=0;i<(int)T.size();i++){
                if(!cnt(T[i]))return false; // an empty opening suffices
                fill(D[i].begin(),D[i].end(),0);
                for(int k=0;k<L;k++)for(W w=T[i][k];w;w&=w-1){
                    auto&r=N[k*64+__builtin_ctzll(w)];
                    for(int j=0;j<L;j++)D[i][j]|=r[j];
                }
            }
            for(int i=0;i<(int)T.size();i++){
                Row before=T[i];
                for(int d:dst[i])for(int k=0;k<L;k++)T[i][k]&=D[d][k];
                change|=before!=T[i];
            }
            if(!change)return true;
        }
    }
};
void setup(){
    array<int,6>x={0,1,2,3,4,5};
    do{if(x[0]<x[5]){
        Ht h(6);for(int k=1;k<6;k++)edge(h,x[k-1],x[k]);
        bad1[ecode(h,31)].push_back(h[5]);
        if(h[4]&32)bad2[ecode(h,15)][h[4]&15]|=1<<(h[5]&15);
    }}while(next_permutation(x.begin(),x.end()));
    int t=0;for(auto&r:bad1)t+=r.size();assert(t==360);
    for(int s=0;s<16;s++)for(int p=0;p<1024;p++){
        Ht h=seed(s,p);int best=16384;array<int,5> g={0,1,2,3,4};
        do{if(g[0]<2&&g[1]<2){
            int ss=0,pp=0,b=1;
            for(int k=0;k<4;k++)if(h[g[sh[k][0]]]&(1<<g[sh[k][1]]))ss|=1<<k;
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b*=2)
                if(h[5+g[i]]&(1<<(5+g[j])))pp|=b;
            best=min(best,1024*ss+pp);
        }}while(next_permutation(g.begin(),g.end()));
        canon[1024*s+p]=best;
    }
}
int main(){
    setup();
    vector<int> keys;
    for(int k=0;k<16384;k++)if(canon[k]==k&&ok(seed(k/1024,k%1024))){keys.push_back(k);alive[k]=true;}
    assert(keys.size()==135);
    int nf=0,ng=0;
    vector<int> remove;
    for(int k:keys){
        int s=k/1024,p=k%1024;Ht h=seed(s,p);auto u=types(h,s,p);
        bool f=forced4(h,u);Game g(h,u);bool live=g.solve();nf+=f;ng+=live;
        if(!live||f)remove.push_back(k);
    }
    assert(ng==58&&remove.size()==84);
    for(int k:remove)alive[k]=false;
    cout<<"baseline: "<<ng<<" nonempty games, "<<nf<<" forced fours, "<<135-remove.size()<<" survive joint test"<<endl;
    int sweep=0;
    while(true){
        remove.clear();
        for(int k:keys)if(alive[k]){
            int s=k/1024,p=k%1024;Ht h=seed(s,p);auto u=types(h,s,p);
            if(forced4(h,u)||!Game(h,u).solve())remove.push_back(k);
        }
        cout<<"private-swap pass "<<++sweep<<" removed "<<remove.size()<<endl;
        for(int k:remove)alive[k]=false;
        if(remove.empty())break;
    }
    int tested=0,closed=0,children=0;
    for(int k:keys)if(alive[k]){
        if(sec()>238)break;
        int s=k/1024,p=k%1024;
        Ht h=seed(s,p);auto u=types(h,s,p);
        Game par(h,u);assert(par.solve());
        int orig=cnt(par.T[par.ix(2,3,4)]),rounds=0,nchild=0;bool complete=true,lost=false;
        while(true){
            rounds++;
            auto old=par.T;
            vector<char> dead(u.size());
            bool change=false;
            for(int z=0;z<(int)u.size();z++){
                if(sec()>244){complete=false;break;}
                int m=u[z],v=par.idx[m];Ht j=add(h,m);
                auto uu=types(j,s,p,&u);bool impossible=forced4(j,uu);
                if(!impossible){
                    Game ch(j,uu);children++;nchild++;
                    vector<int> project(ch.V);
                    iota(project.begin(),project.begin()+10,0);project[10]=v;
                    for(int i=11;i<ch.V;i++)project[i]=par.idx[uu[i-11]&1023];
                    for(int i=0;i<(int)par.cc.size();i++){
                        auto [a,b,c]=par.cc[i];auto& r=ch.T[ch.ix(a,b,c)];
                        for(int y=0;y<ch.V;y++)if(!has(old[i],project[y]))del(r,y);
                    }
                    impossible=!ch.solve();
                    if(!impossible)for(int i=0;i<(int)par.cc.size();i++){
                        auto [a,b,c]=par.cc[i];
                        if(has(par.T[i],v)&&!has(ch.T[ch.ix(a,b,c)],10)){del(par.T[i],v);change=true;}
                    }
                }
                if(impossible){dead[z]=true;change=true;for(auto&r:par.T)del(r,v);}
            }
            if(!par.solve()){lost=true;break;}
            if(!complete||!change)break;
            vector<int> keep;for(int z=0;z<(int)u.size();z++)if(!dead[z])keep.push_back(u[z]);
            if(keep.size()!=u.size()){
                if(forced4(h,keep)){lost=true;break;}
                Game next(h,keep);
                for(int i=0;i<(int)par.cc.size();i++)for(int y=0;y<next.V;y++){
                    int from=y<10?y:par.idx[keep[y-10]];
                    if(!has(par.T[i],from))del(next.T[i],y);
                }
                if(!next.solve()){lost=true;break;}
                par=move(next);u=move(keep);
            }
        }
        if(lost){alive[k]=false;closed++;}
        tested++;
        cout<<"s,p="<<s<<","<<p<<" B-before="<<orig<<" B-after="<<(lost?0:cnt(par.T[par.ix(2,3,4)]))
            <<" rounds="<<rounds<<" child-games="<<nchild<<" status="<<(lost?"closed":complete?"stable":"cutoff")<<endl;
    }
    cout<<"one-point tested="<<tested<<" closed="<<closed<<" child-games="<<children<<" remaining (s,p):";
    for(int k:keys)if(alive[k])cout<<" "<<k/1024<<","<<k%1024;
    cout<<"\nseconds="<<sec()<<endl;
}
'''
compiler = which("g++") or which("clang++") or which("c++")
if compiler is None:
    print("Native compiler unavailable; this one-point refinement was not run.")
else:
    with TemporaryDirectory(prefix="q23_") as d:
        path=Path(d)/"refine.cpp"
        path.write_text(src)
        exe=Path(d)/"refine"
        run([compiler,"-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
        run([str(exe)],check=True)
```

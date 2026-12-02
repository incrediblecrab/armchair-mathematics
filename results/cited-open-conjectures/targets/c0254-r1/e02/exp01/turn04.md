```python
# Extend the same closure test to all 15-vertex seeds and all 14- and
# 16-vertex cubic parents. No data are carried over from earlier runs.
import shutil
import subprocess
import tempfile
from pathlib import Path

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U = unsigned;
using W = uint64_t;
using G = array<U,16>;
using P = array<int,16>;
using Profile = array<W,2>;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
void edge(G& g,int a,int b){assert(a!=b && !(g[a]>>b&1));g[a]|=1u<<b;g[b]|=1u<<a;}
void cut(G& g,int a,int b){assert(g[a]>>b&1);g[a]^=1u<<b;g[b]^=1u<<a;}
U nbr(const G& g,U s){U t=0;for(;s;s&=s-1)t|=g[lb(s)];return t;}
int socket(const G& g,int n){for(int i=0;i<n;++i)if(pc(g[i])==2)return i;return -1;}
vector<pair<int,int>> es(const G& g,int n){
    vector<pair<int,int>> E;
    for(int v=0;v<n;++v)for(U s=g[v]>>(v+1);s;s&=s-1)E.emplace_back(v,v+1+lb(s));
    return E;
}
G refine(const G& g,int n,P col,int nc){
    P ord{}; for(int i=0;i<n;++i)ord[i]=i;
    while(nc<n){
        array<W,16> key{};
        for(int v=0;v<n;++v){
            key[v]=W(col[v])<<40;
            for(U s=g[v];s;s&=s-1)key[v]+=W(1)<<(2*col[lb(s)]);
        }
        sort(ord.begin(),ord.begin()+n,[&](int a,int b){return key[a]<key[b];});
        int t=0;
        for(int i=0;i<n;++i){t+=(i && key[ord[i]]!=key[ord[i-1]]);col[ord[i]]=t;}
        if(++t==nc)break;
        nc=t;
    }
    if(nc==n){
        G out{};
        for(int v=0;v<n;++v)for(U s=g[v];s;s&=s-1)out[col[v]]|=1u<<col[lb(s)];
        return out;
    }
    P sz{};for(int v=0;v<n;++v)++sz[col[v]];
    int k=-1;for(int i=0;i<nc;++i)if(sz[i]>1 && (k<0||sz[i]<sz[k]))k=i;
    G best{};bool first=true;
    for(int a=0;a<n;++a)if(col[a]==k){
        P c=col;
        for(int v=0;v<n;++v)c[v]+=(col[v]>k||(col[v]==k && v!=a));
        G z=refine(g,n,c,nc+1);if(first||z<best)best=z;first=false;
    }
    return best;
}
G canon(const G& g,int n){
    array<__uint128_t,16> key{};
    P ord{},c{};
    for(int v=0;v<n;++v){
        ord[v]=v;U f=1u<<v,seen=f;
        for(int j=0;j<n;++j){key[v]=(key[v]<<5)|pc(f);f=nbr(g,f)&~seen;seen|=f;}
    }
    sort(ord.begin(),ord.begin()+n,[&](int a,int b){return key[a]<key[b];});
    int k=0;for(int i=0;i<n;++i){k+=(i && key[ord[i]]!=key[ord[i-1]]);c[ord[i]]=k;}
    return refine(g,n,c,k+1);
}

// Truth tables of the two forbidden monochromatic assignments to each triple.
// Six low vertex bits select a bit in a word; the rest select the word.
struct Masks{
    int n,words;
    vector<vector<W>> table;
    int index[16][16][16]{};
    Masks(int n):n(n),words(max(1,(1<<n)/64)){
        for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c){
            int id=table.size();table.emplace_back(words,0);
            for(int i=0;i<(1<<n);++i){
                U x=i&((1u<<a)|(1u<<b)|(1u<<c));
                if(x && pc(x)!=3)table.back()[i>>6]|=W(1)<<(i&63);
            }
            index[a][b][c]=index[a][c][b]=index[b][a][c]=index[b][c][a]=
            index[c][a][b]=index[c][b][a]=id;
        }
    }
    template<class F> void visit(const G& g,F apply)const{
        vector<W> ok(words,~W(0));
        if(n<6)ok[0]=(W(1)<<(1<<n))-1;
        for(int v=0;v<n;++v)for(U x=g[v];x;x&=x-1)
            for(U y=x&(x-1);y;y&=y-1){
                const auto& T=table[index[v][lb(x)][lb(y)]];
                for(int j=0;j<words;++j)ok[j]&=T[j];
            }
        for(int j=0;j<words;++j)for(W x=ok[j];x;x&=x-1)
            apply(U(j*64+__builtin_ctzll(x)));
    }
};
W weight(int w){return W(1)<<(w+24);}
int covered(Profile p){
    // A=({-1},empty), B=({+1},{-1}).
    return int(bool(p[0]&weight(-1)))+2*int(bool(p[0]&weight(1))&&bool(p[1]&weight(-1)));
}
void witness(const G& g,int n,int r,int a,int b,int types,Profile p){
    cout<<"NEW: n,root,child terminals,types,profile bitmasks (bias 24): "
        <<n<<" "<<r<<" "<<a<<" "<<b<<" "<<types<<" "<<p[0]<<" "<<p[1]<<"; edges:";
    for(auto [i,j]:es(g,n))cout<<" "<<i<<","<<j;
    cout<<endl;
}
void seedtest(const set<G>& arms,int n,const Masks& masks){
    array<long,4> count{};set<Profile> distinct;
    for(auto& g:arms){
        int r=socket(g,n);Profile p{};
        masks.visit(g,[&](U m){
            int c=m>>r&1;
            if(!c||!(g[r]&m))p[c]|=weight(2*pc(m)-n);
        });
        distinct.insert(p);int k=covered(p);if(!k && !count[0])witness(g,n,r,-1,-1,0,p);
        ++count[k];
    }
    cout<<"seeds "<<n<<" total "<<arms.size()<<" distinct "<<distinct.size()
        <<" neither/Aonly/Bonly/both";for(long x:count)cout<<" "<<x;cout<<endl;
}
void blocktest(const set<G>& cubes,int n,const Masks& masks){
    array<long,4> count{};long good=0,bad=0;set<Profile> distinct;
    for(auto& g:cubes)for(int v=0;v<n;++v){
        G h{};U lo=(1u<<v)-1;int l=0;
        for(int u=0;u<n;++u)if(u!=v)h[l++]=(g[u]&lo)|((g[u]>>(v+1))<<v);
        U f=1,seen=1;
        while(f){f=nbr(h,f)&~seen;seen|=f;}
        if(pc(seen)!=l){++bad;continue;}++good;
        int t[3],nt=0;for(int u=0;u<l;++u)if(pc(h[u])==2)t[nt++]=u;
        assert(nt==3);
        Profile ps[3][4]{};
        masks.visit(h,[&](U m){
            int c[3],s[3];bool free[3];
            for(int i=0;i<3;++i){
                c[i]=m>>t[i]&1;s[i]=2*c[i]-1;
                free[i]=!(h[t[i]]&(c[i]?m:~m));
            }
            int w=2*pc(m)-l;
            for(int i=0;i<3;++i)if(!c[i]||free[i]){
                int a=(i+1)%3,b=(i+2)%3;
                for(int k=0;k<4;++k){
                    // An A child has only the opposite-color mode of weight -s.
                    // A B child has opposite weight +s, and same weight -s if free.
                    int z=w+((k&1)?s[a]:-s[a])+((k&2)?s[b]:-s[b]);
                    W x=weight(z);
                    if((k&1)&&free[a])x|=weight(z-2*s[a]);
                    if((k&2)&&free[b])x|=weight(z-2*s[b]);
                    if(k==3&&free[a]&&free[b])x|=weight(z-2*s[a]-2*s[b]);
                    ps[i][k][c[i]]|=x;
                }
            }
        });
        for(int i=0;i<3;++i)for(int k=0;k<4;++k){
            auto p=ps[i][k];distinct.insert(p);int d=covered(p);
            if(!d&&!count[0])witness(h,l,t[i],t[(i+1)%3],t[(i+2)%3],k,p);
            ++count[d];
        }
    }
    cout<<"cubes "<<n<<" total "<<cubes.size()<<" connected/skipped "<<good<<"/"<<bad
        <<" output profiles "<<distinct.size()<<" neither/Aonly/Bonly/both";
    for(long x:count)cout<<" "<<x;cout<<endl;
}
int main(){
    array<set<G>,17> A,C;
    G k4{};for(int i=0;i<4;++i)for(int j=0;j<i;++j)edge(k4,i,j);C[4].insert(k4);
    int expected[]={0,0,1,2,5,19,85,509,4060};
    for(int n=5;n<=15;n+=2){
        for(auto& g:C[n-1])for(auto [a,b]:es(g,n-1)){
            G h=g;cut(h,a,b);edge(h,a,n-1);edge(h,b,n-1);A[n].insert(canon(h,n));
        }
        for(auto& g:A[n-2]){
            G h=g;int p=socket(g,n-2),a=lb(g[p]),b=lb(g[p]&(g[p]-1)),u=n-2,v=n-1;
            cut(h,p,a);cut(h,p,b);edge(h,p,u);edge(h,p,v);edge(h,u,v);edge(h,u,a);edge(h,v,b);
            A[n].insert(canon(h,n));
        }
        for(auto& g:A[n-4]){
            G h=g;int p=socket(g,n-4),r=n-4,u=n-3,v=n-2,t=n-1;
            edge(h,p,t);edge(h,t,u);edge(h,t,v);edge(h,u,v);edge(h,u,r);edge(h,v,r);
            A[n].insert(canon(h,n));
        }
        Masks masks(n);
        seedtest(A[n],n,masks);
        for(auto& g:A[n]){
            int p=socket(g,n);
            for(auto [a,b]:es(g,n))if(a!=p&&b!=p){
                G h=g;cut(h,a,b);edge(h,a,n);edge(h,b,n);edge(h,p,n);
                C[n+1].insert(canon(h,n+1));
            }
        }
        assert(C[n+1].size()==unsigned(expected[(n+1)/2]));
        blocktest(C[n+1],n+1,masks);
    }
}
"""
with tempfile.TemporaryDirectory(prefix="quasi-closure-") as tmp:
    path = Path(tmp)
    (path/"main.cc").write_text(source)
    cxx = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cxx, "-O3", "-std=c++17", str(path/"main.cc"), "-o", str(path/"check")], check=True)
    subprocess.run([str(path/"check")], check=True)
```

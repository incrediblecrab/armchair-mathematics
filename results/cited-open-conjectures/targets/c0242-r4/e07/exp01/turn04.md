```python
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using G=array<int,5>;
using Key=uint64_t;
Key pack(const G& g){Key k=0;for(int e:g)k=(k<<8)|e;return k;}
G unpack(Key k){G g;for(int i=4;i>=0;i--,k>>=8)g[i]=k&255;return g;}
Key canon(G g){Key k=pack(g);reverse(g.begin(),g.end());return min(k,pack(g));}
int span(const G& g){return g[0]+g[1]+g[2]+g[3]+g[4];}
long long choose(int n,int k){
    long long t=1;for(int j=1;j<=k;j++)t=t*(n-j+1)/j;return t;
}
long long census(int w){
    long long a=w%2?5*choose((w-1)/2,4):choose(w/2-1,4);
    return (a+choose((w-1)/4,2))/2;
}
void uniq(vector<Key>& v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}

template<int P> struct Filter {
    using Byte=uint8_t;
    struct Cell{Byte a,b,k,l,q;};
    struct Point{Byte a,b,z;};
    array<array<Byte,2*P>,P> D,H;
    array<Byte,P> inv{};
    vector<Cell> cells;
    array<vector<vector<Point>>,P> table;
    array<bool,P> ready{};
    int oldg=-1,oldh=-1;
    Filter(){
        static_assert(P<255);
        inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
        for(int x=0;x<2*P;x++){
            D[0][x]=H[0][x]=1;
            for(int i=1;i<P;i++){
                D[i][x]=D[i-1][x]*(x+i)%P;
                H[i][x]=H[i-1][x]*(x+P-i+1)%P;
            }
        }
    }
    void prefix(int g,int h){
        if(g==oldg && h==oldh)return;
        oldg=g;oldh=h;ready.fill(false);cells.clear();
        // In the regular prefix the first two consecutive binomial ratios
        // are units. Divide only by products already known to be units.
        for(int a=0;a<P-g-h;a++)for(int b=g+h;b<P;b++){
            int d0=D[g][a],d1=D[h][a+g],h0=H[g][b],h1=H[h][b-g];
            int den=inv[g*h0*h1%P];
            int k=(g+h)*h0*d1%P*den%P,l=h*d0*d1%P*den%P;
            cells.push_back({Byte(a),Byte(b),Byte(k),Byte(l),Byte(h0*inv[d0]%P)});
        }
    }
    bool has(const G& g){
        int s[6]={},J[6];
        for(int i=0;i<5;i++)s[i+1]=s[i]+g[i];
        for(int i=0;i<6;i++){
            uint64_t z=1;
            for(int j=0;j<6;j++)if(i!=j)z*=abs(s[i]-s[j]);
            int t=z%P;J[i]=(s[i]&1)?P-t:t;
        }
        prefix(g[0],g[1]);
        int r=J[0]*inv[J[1]]%P,t=J[2]*inv[J[1]]%P;
        if(!ready[r]){
            auto &bs=table[r];
            if(bs.empty())bs.resize(P);else for(auto &v:bs)v.clear();
            Byte root[P];
            for(int q=0;q<P;q++)root[q]=q==r?P:g[0]*r%P*inv[(r-q+P)%P]%P;
            for(const auto c:cells){
                int y=(c.k+P*P-r*c.l)%P;
                if(y)bs[y].push_back({c.a,c.b,root[c.q]});
            }
            ready[r]=true;
        }
        for(const auto c:table[r][t]){
            bool ok=true;
            for(int i=2;i<5;i++){
                int x=J[i]*D[g[i]][c.a+s[i]],y=J[i+1]*H[g[i]][c.b+P-s[i]];
                int l=c.z==P?1:s[i]-c.z,u=c.z==P?1:s[i+1]-c.z;
                if((x*u-y*l)%P){ok=false;break;}
            }
            if(ok)return true;
        }
        return false;
    }
};
using Counts=array<long long,6>;
template<int P>void first(int low,int high,vector<Key>& hits,vector<Counts>& n){
    Filter<P> f;
    G g;
    auto visit=[&](auto&& self,int i,int w,int odds)->void{
        if(i==5){
            if(w<low)return;
            Key k=pack(g),c=canon(g);
            n[w][0]+=(k==c);
            if(f.has(g))hits.push_back(c);
            return;
        }
        for(int e=1;w+e+4-i<=high;e++){
            int o=odds+(e&1);
            if(o>1 || w+e+2*(4-i)-(1-o)>high)continue;
            g[i]=e;self(self,i+1,w+e,o);
        }
    };
    visit(visit,0,0,0);uniq(hits);
    for(Key k:hits)n[span(unpack(k))][1]++;
}
template<int P>void nextprime(vector<Key>& hits,vector<Counts>& n,int col){
    if(hits.empty())return;
    vector<Key> both=hits;
    for(Key k:hits){G g=unpack(k);reverse(g.begin(),g.end());both.push_back(pack(g));}
    uniq(both);hits.clear();
    Filter<P> f;
    for(Key k:both){G g=unpack(k);if(f.has(g))hits.push_back(canon(g));}
    uniq(hits);
    for(Key k:hits)n[span(unpack(k))][col]++;
}
template<int P,int Q,int R,int S,int T>
void block(int l,int u,bool check=false){
    assert(u<P && P<Q && Q<R && R<S && S<T);
    vector<Counts> n(u+1);
    vector<Key> hits;
    first<P>(l,u,hits,n);
    nextprime<Q>(hits,n,2);nextprime<R>(hits,n,3);
    nextprime<S>(hits,n,4);nextprime<T>(hits,n,5);
    Counts total{};
    for(int w=l;w<=u;w++){
        assert(n[w][0]==census(w));
        for(int j=0;j<6;j++)total[j]+=n[w][j];
    }
    if(check){
        assert((n[117]==Counts{1060878,11139,109,1,0,0}));
        assert((n[118]==Counts{212338,2308,29,0,0,0}));
        assert((n[119]==Counts{1138018,12178,127,4,0,0}));
        assert((n[120]==Counts{227766,2603,73,3,0,0}));
        puts("Reproduced all per-prime counts at W=117..120.");
    } else {
        printf("W=%d..%d primes=%d,%d,%d,%d,%d patterns then survivors:",
               l,u,P,Q,R,S,T);
        for(auto t:total)printf(" %lld",t);
        puts("");
        for(Key k:hits){
            printf("UNRESOLVED gaps");for(int e:unpack(k))printf(" %d",e);puts("");
        }
        if(hits.empty()){
            long long c=0;for(int w=9;w<=u;w++)c+=census(w);
            printf("Cumulative pattern census through %d = %lld\n",u,c);
        }
    }
    fflush(stdout);
}
int main(){
    auto t=chrono::steady_clock::now();
    auto stop=[&](){
        double s=chrono::duration<double>(chrono::steady_clock::now()-t).count();
        printf("elapsed %.1f\n",s);fflush(stdout);return s>188;
    };
    block<127,131,137,139,149>(117,120,true);
    block<127,131,137,139,149>(121,126);if(stop())return 0;
    block<137,139,149,151,157>(127,136);if(stop())return 0;
    block<149,151,157,163,167>(137,144);if(stop())return 0;
    block<157,163,167,173,179>(145,152);if(stop())return 0;
    block<163,167,173,179,181>(153,160);if(stop())return 0;
    block<173,179,181,191,193>(161,166);if(stop())return 0;
    block<173,179,181,191,193>(167,172);if(stop())return 0;
    block<179,181,191,193,197>(173,178);if(stop())return 0;
    block<191,193,197,199,211>(179,184);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td) / "sixcuts"
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True)
    subprocess.run([str(exe)], check=True)
```

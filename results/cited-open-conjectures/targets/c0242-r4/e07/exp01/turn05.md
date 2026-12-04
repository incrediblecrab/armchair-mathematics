```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using K=uint64_t;
using G=array<int,5>;
using Stats=array<long long,6>;
K pack(G g){K k=0;for(int e:g)k=(k<<8)|e;return k;}
G unpack(K k){G g;for(int i=4;i>=0;i--,k>>=8)g[i]=k&255;return g;}
K rev(G g){reverse(g.begin(),g.end());return pack(g);}
int span(G g){int w=0;for(int e:g)w+=e;return w;}
void uniq(vector<K>& a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
long long choose(int n,int j){
    if(n<j)return 0;
    long long t=1;for(int i=1;i<=j;i++)t=t*(n-i+1)/i;return t;
}
long long census(int w){
    long long a=w%2?5*choose((w-1)/2,4):choose(w/2-1,4);
    return (a+choose((w-1)/4,2))/2;
}

template<int P> struct Filter{
    using B=uint8_t;
    struct Point{B a,b,z;};
    struct Cell{B a,b,k,l,q;};
    array<array<B,2*P>,P> D,H;
    array<B,P> inv{};
    array<vector<vector<Point>>,P> table;
    array<bool,P> ready{};
    vector<Cell> cells;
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
        for(int a=0;a<P-g-h;a++)for(int b=g+h;b<P;b++){
            int d0=D[g][a],d1=D[h][a+g],h0=H[g][b],h1=H[h][b-g];
            int den=inv[g*h0*h1%P];
            assert(den && d0 && d1);
            cells.push_back({B(a),B(b),B((g+h)*h0*d1%P*den%P),
                             B(h*d0*d1%P*den%P),B(h0*inv[d0]%P)});
        }
    }
    void prepare(int r,int g){
        if(ready[r])return;
        auto& bs=table[r];
        if(bs.empty())bs.resize(P);else for(auto& v:bs)v.clear();
        B root[P];
        for(int q=0;q<P;q++)root[q]=q==r?P:g*r%P*inv[(r-q+P)%P]%P;
        for(auto c:cells){
            int t=(c.k+P*P-r*c.l)%P;
            if(t)bs[t].push_back({c.a,c.b,root[c.q]});
        }
        ready[r]=true;
    }
    static void js(const int* s,int* J){
        for(int i=0;i<6;i++){
            uint64_t z=1;
            for(int j=0;j<6;j++)if(i!=j)z*=abs(s[i]-s[j]);
            int t=z%P;J[i]=(s[i]&1)?P-t:t;
        }
    }
    bool has(G g,bool reversed_only){
        int s[6]={},J[6];for(int i=0;i<5;i++)s[i+1]=s[i]+g[i];
        js(s,J);prefix(g[0],g[1]);
        int r=J[0]*inv[J[1]]%P,t=J[2]*inv[J[1]]%P;
        prepare(r,g[0]);
        for(auto c:table[r][t]){
            // If both ends are regular, the canonical orientation covers this point.
            int db=P-c.a,hb=c.b+1;
            if(reversed_only && !(s[3]<db && db<=s[5]) &&
                                !(s[3]<hb && hb<=s[5]))continue;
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
    bool direct(G g){
        // Independent, unnormalized test: all five division-free rows at every
        // residue pair, including pairs with zeros in the prefix and suffix.
        int s[6]={},J[6];for(int i=0;i<5;i++)s[i+1]=s[i]+g[i];js(s,J);
        for(int a=0;a<P;a++)for(int b=0;b<P;b++){
            int u=0,v=0;bool ok=true;
            for(int i=0;i<5;i++){
                int x=J[i]*D[g[i]][a+s[i]]%P,y=J[i+1]*H[g[i]][b+P-s[i]]%P;
                int U=x-y,V=(s[i+1]*x-s[i]*y)%P;
                if((u*V-v*U)%P){ok=false;break;}
                if(!u && !v){u=U;v=V;}
            }
            if(ok)return true;
        }
        return false;
    }
};
template<int P>void first(int low,int high,vector<K>& hits,vector<Stats>& n){
    Filter<P> f;
    G g;
    auto visit=[&](auto&& self,int i,int w,int odds)->void{
        if(i==5){
            K k=pack(g),r=rev(g);
            n[w][0]+=(k<=r);
            if(f.has(g,k>r))hits.push_back(min(k,r));
            return;
        }
        int lo=i==4?max(1,low-w):1;
        for(int e=lo;w+e+4-i<=high;e++){
            int o=odds+(e&1);
            if(o>1 || w+e+2*(4-i)-(1-o)>high)continue;
            g[i]=e;self(self,i+1,w+e,o);
        }
    };
    visit(visit,0,0,0);uniq(hits);
    for(K k:hits)n[span(unpack(k))][1]++;
}
template<int P>void nextprime(vector<K>& hits,vector<Stats>& n,int col){
    if(hits.empty())return;
    vector<K> both=hits;
    for(K k:hits)both.push_back(rev(unpack(k)));
    uniq(both);hits.clear();Filter<P> f;
    for(K k:both){
        G g=unpack(k);K r=rev(g);
        if(f.has(g,k>r))hits.push_back(min(k,r));
    }
    uniq(hits);for(K k:hits)n[span(unpack(k))][col]++;
}
template<int P,int Q,int R,int S,int T>
void block(int l,int u,bool baseline=false){
    assert(u<P && P<Q && Q<R && R<S && S<T);
    vector<Stats> n(u+1);vector<K> hits;
    first<P>(l,u,hits,n);
    // Compare positive and negative first-prime decisions to full rank scans.
    Filter<P> verifier;
    unsigned state=uint32_t(98731+l);
    auto randu=[&](){state=1664525u*state+1013904223u;return state;};
    int checked=0;
    for(int i=0;i<40 && !hits.empty();i++){
        assert(verifier.direct(unpack(hits[randu()%hits.size()])));
        checked++;
    }
    for(int i=0;i<160;i++){
        int w=l+randu()%(u-l+1),j=(w%2)?int(randu()%5):-1;
        G g;for(int k=0;k<5;k++)g[k]=k==j?1:2;
        int left=(w-(j<0?10:9))/2;
        for(int k=0;k<4;k++){int e=randu()%(left+1);g[k]+=2*e;left-=e;}
        g[4]+=2*left;
        bool got=binary_search(hits.begin(),hits.end(),min(pack(g),rev(g)));
        assert(verifier.direct(g)==got);checked++;
    }
    nextprime<Q>(hits,n,2);nextprime<R>(hits,n,3);
    nextprime<S>(hits,n,4);nextprime<T>(hits,n,5);
    Stats sum{};
    for(int w=l;w<=u;w++){
        assert(n[w][0]==census(w));
        for(int j=0;j<6;j++)sum[j]+=n[w][j];
    }
    if(baseline)assert((sum==Stats{17378260,147424,1206,17,0,0}));
    printf("W %d..%d primes %d %d %d %d %d; patterns then survivors",l,u,P,Q,R,S,T);
    for(auto x:sum)printf(" %lld",x);
    printf("; direct cross-checks %d\n",checked);
    for(K k:hits){printf("UNRESOLVED gaps");for(int e:unpack(k))printf(" %d",e);puts("");}
    long long c=0;for(int w=9;w<=u;w++)c+=census(w);
    printf("Cumulative pattern census %lld\n",c);fflush(stdout);
}
int main(){
    auto t=chrono::steady_clock::now();
    auto secs=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t).count();};
    block<173,179,181,191,193>(167,172,true);
    block<179,181,191,193,197>(173,178);
    printf("Elapsed %.1f\n",secs());fflush(stdout);
    block<191,193,197,199,211>(179,184);
    printf("Elapsed %.1f\n",secs());fflush(stdout);
    if(secs()>198)return 0;
    block<191,193,197,199,211>(185,190);
    printf("Elapsed %.1f\n",secs());fflush(stdout);
    if(secs()>215)return 0;
    block<197,199,211,223,227>(191,194);
    printf("Elapsed %.1f\n",secs());fflush(stdout);
}
'''
with TemporaryDirectory() as td:
    exe = Path(td) / "sixcuts"
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=source, text=True, check=True)
    subprocess.run([str(exe)], check=True)
```

```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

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
using Counts=array<long long,6>;
Key pack(G g){Key k=0;for(int e:g)k=(k<<8)|e;return k;}
G unpack(Key k){G g;for(int i=4;i>=0;i--,k>>=8)g[i]=k&255;return g;}
Key refl(G g){reverse(g.begin(),g.end());return pack(g);}
int width(G g){int w=0;for(int e:g)w+=e;return w;}
void uniq(vector<Key>& v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
long long C(int n,int j){
    if(n<j)return 0;
    long long t=1;for(int i=1;i<=j;i++)t=t*(n-i+1)/i;return t;
}
long long census(int w){
    long long all=w%2?5*C((w-1)/2,4):C(w/2-1,4);
    return (all+C((w-1)/4,2))/2;
}

template<int P>struct Sieve{
    using B=uint8_t;
    struct Cell{B a,b,k,l,q;};
    struct Point{B a,b,z;};
    array<array<B,2*P>,P> D,H;
    array<B,P> inv{};
    array<vector<vector<Point>>,P> bucket;
    array<bool,P> ready{};
    vector<Cell> cells;
    int g0=-1,g1=-1;
    Sieve(){
        static_assert(P<255);
        inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
        for(int z=0;z<2*P;z++){
            D[0][z]=H[0][z]=1;
            for(int e=1;e<P;e++){
                D[e][z]=D[e-1][z]*(z+e)%P;
                H[e][z]=H[e-1][z]*(z+P-e+1)%P;
            }
        }
    }
    void prefix(int g,int h){
        if(g==g0 && h==g1)return;
        g0=g;g1=h;ready.fill(false);cells.clear();
        for(int a=0;a<P-g-h;a++)for(int b=g+h;b<P;b++){
            int d0=D[g][a],d1=D[h][a+g],h0=H[g][b],h1=H[h][b-g];
            int den=inv[g*h0*h1%P];
            cells.push_back({B(a),B(b),B((g+h)*h0*d1%P*den%P),
                             B(h*d0*d1%P*den%P),B(h0*inv[d0]%P)});
        }
    }
    void fill(int r){
        if(ready[r])return;
        auto& bs=bucket[r];
        if(bs.empty())bs.resize(P);else for(auto& v:bs)v.clear();
        B root[P];
        for(int q=0;q<P;q++)root[q]=q==r?P:g0*r%P*inv[(r-q+P)%P]%P;
        for(auto c:cells){
            int t=(c.k+P*P-r*c.l)%P;
            if(t)bs[t].push_back({c.a,c.b,root[c.q]});
        }
        ready[r]=true;
    }
    bool has(G g,bool reversed_only){
        int s[6]={},J[6];for(int i=0;i<5;i++)s[i+1]=s[i]+g[i];
        for(int i=0;i<6;i++){
            uint64_t z=1;for(int j=0;j<6;j++)if(i!=j)z*=abs(s[i]-s[j]);
            int t=z%P;J[i]=(s[i]&1)?P-t:t;
        }
        prefix(g[0],g[1]);
        int r=J[0]*inv[J[1]]%P,t=J[2]*inv[J[1]]%P;
        fill(r);
        const B* d2=D[g[2]].data()+s[2];
        const B* h2=H[g[2]].data()+P-s[2];
        for(auto c:bucket[r][t]){
            if(reversed_only && !(s[3]<P-c.a && P-c.a<=s[5]) &&
                                 !(s[3]<=c.b && c.b<s[5]))continue;
            int l=c.z==P?1:s[2]-c.z,u=c.z==P?1:s[3]-c.z;
            if((J[2]*d2[c.a]*u-J[3]*h2[c.b]*l)%P)continue;
            bool ok=true;
            for(int i=3;i<5;i++){
                l=u;u=c.z==P?1:s[i+1]-c.z;
                int x=J[i]*D[g[i]][c.a+s[i]],y=J[i+1]*H[g[i]][c.b+P-s[i]];
                if((x*u-y*l)%P){ok=false;break;}
            }
            if(ok)return true;
        }
        return false;
    }
};
template<int P>void first(int low,int high,vector<Key>& hits,vector<Counts>& n){
    Sieve<P> f;
    G g;
    auto visit=[&](auto&& self,int i,int w,int odds)->void{
        if(i==5){
            Key k=pack(g),r=refl(g);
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
    for(Key k:hits)n[width(unpack(k))][1]++;
}
template<int P>void nextprime(vector<Key>& hits,vector<Counts>& n,int col){
    if(hits.empty())return;
    vector<Key> both=hits;
    for(Key k:hits)both.push_back(refl(unpack(k)));
    uniq(both);hits.clear();Sieve<P> f;
    for(Key k:both){
        G g=unpack(k);Key r=refl(g);
        if(f.has(g,k>r))hits.push_back(min(k,r));
    }
    uniq(hits);for(Key k:hits)n[width(unpack(k))][col]++;
}
template<int P,int Q,int R,int S,int T>
void block(int l,int u){
    assert(u<P && P<Q && Q<R && R<S && S<T);
    vector<Counts> n(u+1);vector<Key> hits;
    first<P>(l,u,hits,n);nextprime<Q>(hits,n,2);nextprime<R>(hits,n,3);
    nextprime<S>(hits,n,4);nextprime<T>(hits,n,5);
    Counts sum{};
    for(int w=l;w<=u;w++){
        assert(n[w][0]==census(w));
        for(int j=0;j<6;j++)sum[j]+=n[w][j];
    }
    printf("W=%d..%d primes=%d,%d,%d,%d,%d classes then survivors:",l,u,P,Q,R,S,T);
    for(auto x:sum)printf(" %lld",x);
    puts("");
    for(Key k:hits){printf("UNRESOLVED gaps");for(int e:unpack(k))printf(" %d",e);puts("");}
    long long c=0;for(int w=9;w<=u;w++)c+=census(w);
    printf("Cumulative census %lld\n",c);fflush(stdout);
}
int main(){
    auto t=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t).count();};
    block<191,193,197,199,211>(185,190);
    printf("elapsed %.1f\n",sec());fflush(stdout);
    if(sec()>175)return 0;
    block<197,199,211,223,227>(191,196);
    printf("elapsed %.1f\n",sec());fflush(stdout);
    if(sec()>198)return 0;
    block<211,223,227,229,233>(197,200);
    printf("elapsed %.1f\n",sec());fflush(stdout);
}
'''
with TemporaryDirectory() as td:
    exe = Path(td) / "sixcuts"
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True)
    subprocess.run([str(exe)], check=True)
```

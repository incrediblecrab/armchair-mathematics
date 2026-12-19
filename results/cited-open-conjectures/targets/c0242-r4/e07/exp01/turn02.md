```python
import os
import shutil
import subprocess
import tempfile

src = r'''
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <vector>
using namespace std;

using Six = array<int,6>;
struct Prime {
    virtual bool possible(const Six&, const array<int,5>&) = 0;
    virtual ~Prime() = default;
};

template<int P> struct Sieve : Prime {
    int D[P][2*P], H[P][2*P], inv[P];
    int g0=-1,g1=-1;
    struct Cell { unsigned short ab; unsigned char k,l; bool singular; };
    vector<Cell> cells;
    vector<vector<unsigned short>> buckets[P];
    Sieve() {
        inv[1]=1;
        for(int i=2;i<P;i++) inv[i]=P-(P/i)*inv[P%i]%P;
        for(int x=0;x<2*P;x++){
            D[0][x]=H[0][x]=1;
            for(int g=1;g<P;g++){
                D[g][x]=D[g-1][x]*(x+g)%P;
                H[g][x]=H[g-1][x]*(x+P-g+1)%P;
            }
        }
    }
    void prefix(int g,int h){
        if(g==g0 && h==g1) return;
        g0=g; g1=h;
        cells.clear();
        for(auto &b:buckets) b.clear();
        for(int a=0;a<P;a++) for(int b=0;b<P;b++){
            int d0=D[g][a],d1=D[h][a+g],h0=H[g][b],h1=H[h][b+P-g];
            int den=g*h0*h1%P, k=(g+h)*h0*d1%P,l=h*d0*d1%P;
            if(den) { k=k*inv[den]%P; l=l*inv[den]%P; }
            cells.push_back({(unsigned short)(256*a+b),(unsigned char)k,
                             (unsigned char)l,!den});
        }
    }
    bool possible(const Six& s,const array<int,5>& gaps) override {
        Six J;
        for(int i=0;i<6;i++){
            int z=(s[i]&1)?P-1:1;
            for(int t:s) if(t!=s[i]) z=z*abs(t-s[i])%P;
            J[i]=z;
        }
        int g=gaps[0],h=gaps[1];
        prefix(g,h);
        int r=J[0]*inv[J[1]]%P, t=J[2]*inv[J[1]]%P;
        auto& bs=buckets[r];
        if(bs.empty()){
            bs.resize(P+1);
            for(auto c:cells){
                int y=(c.k+P*P-r*c.l)%P;
                if(!c.singular) bs[y].push_back(c.ab);
                else if(!y) bs[P].push_back(c.ab);
            }
        }
        g=gaps[3]; h=gaps[4];
        int c0=h*J[3]%P, c1=(g+h)*J[4]%P, c2=g*J[5]%P;
        const int *d0=D[g]+s[3], *d1=D[h]+s[4];
        const int *h0=H[g]+P-s[3], *h1=H[h]+P-s[4];
        // A three-node collinearity condition on each end is necessary.
        // On survivors, demand rank <=1 of all five division-free rows.
        for(int bucket:{t,P}) for(unsigned short ab:bs[bucket]){
            int a=ab>>8,b=ab&255;
            if((d1[a]*(c0*d0[a]-c1*h0[b])+c2*h0[b]*h1[b])%P) continue;
            int u=0,v=0;
            bool ok=true;
            for(int i:{0,4,2,1,3}){
                int e=gaps[i], x=J[i]*D[e][a+s[i]]%P, y=J[i+1]*H[e][b+P-s[i]]%P;
                int U=x-y,V=(s[i+1]*x-s[i]*y)%P;
                if((u*V-v*U)%P){ok=false;break;}
                if(!u && !v){u=U;v=V;}
            }
            if(ok) return true;
        }
        return false;
    }
};

int main(){
    vector<unique_ptr<Prime>> small,big;
    small.emplace_back(new Sieve<43>);small.emplace_back(new Sieve<47>);
    small.emplace_back(new Sieve<53>);small.emplace_back(new Sieve<59>);
    big.emplace_back(new Sieve<73>);big.emplace_back(new Sieve<79>);
    big.emplace_back(new Sieve<83>);big.emplace_back(new Sieve<89>);
    big.emplace_back(new Sieve<97>);big.emplace_back(new Sieve<101>);
    array<long long,8> subtotal{},baseline{};
    auto start=chrono::steady_clock::now();
    for(int W=9;W<=72;W++){
        auto &ps=(W<=40)?small:big;
        array<long long,8> n{};
        array<int,5> g;
        auto walk=[&](auto&& self,int i,int left,int odds)->void{
            if(i==5){
                if(left) return;
                for(int j=0;j<2;j++){
                    if(g[j]>g[4-j]) return;
                    if(g[j]<g[4-j]) break;
                }
                Six s{};for(int j=0;j<5;j++)s[j+1]=s[j]+g[j];
                ++n[0];
                for(int j=0;j<(int)ps.size();j++) if(!ps[j]->possible(s,g)){
                    ++n[j+1];return;
                }
                ++n[7];printf("UNRESOLVED W=%d gaps=",W);
                for(int x:g)printf("%d,",x);
                puts("");fflush(stdout);
                return;
            }
            for(int v=(i==4?left:1);v<=left-(4-i);v++){
                int o=odds+(v&1);
                if(o>(W&1))continue;
                int rest=4-i, need=(W&1)-o;
                if(need>rest || left-v<2*rest-need)continue;
                g[i]=v;self(self,i+1,left-v,o);
            }
        };
        walk(walk,0,W,0);
        auto &tot=(W<=40)?baseline:subtotal;
        for(int j=0;j<8;j++)tot[j]+=n[j];
        if(W==40){
            assert((baseline==array<long long,8>{46752,45743,990,19,0,0,0,0}));
            puts("Through W=40: optimized sieve reproduced all previous totals.");
        }
        if(W>40){
            printf("W %d counts",W);for(auto z:n)printf(" %lld",z);
            printf(" elapsed %.1f\n",chrono::duration<double>(chrono::steady_clock::now()-start).count());
        }
        fflush(stdout);
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>220)break;
    }
    printf("NEW TOTAL");for(auto z:subtotal)printf(" %lld",z);puts("");
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "sixcuts")
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        print("No C++ compiler; use NumPy batching instead.")
    else:
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        subprocess.run([exe], check=True)
```

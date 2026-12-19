```python
import os, shutil, subprocess, tempfile

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <vector>
using namespace std;
using K=uint64_t;
using G=array<int,5>;
K key(G g){K k=0;for(int e:g)k=(k<<8)|e;return k;}
G unpack(K k){G g;for(int i=4;i>=0;i--,k>>=8)g[i]=k&255;return g;}
K canonical(G g){K k=key(g);reverse(g.begin(),g.end());return min(k,key(g));}
int span(G g){int w=0;for(int x:g)w+=x;return w;}
long long C(int n,int j){
    if(n<j)return 0;
    long long z=1;for(int i=1;i<=j;i++)z=z*(n-i+1)/i;return z;
}
long long census(int w){
    long long all=w%2?5*C((w-1)/2,4):C(w/2-1,4);
    return (all+C((w-1)/4,2))/2;
}

struct Base{virtual bool has(G)=0;virtual ~Base()=default;};
template<int P> struct Filter:Base{
    int D[P][2*P], H[P][2*P], inv[P];
    struct Cell{unsigned char a,b,k,l,q;};
    struct Point{unsigned char a,b,z;};
    vector<Cell> cells;
    array<array<vector<Point>,P>,P> table;
    array<bool,P> ready{};
    int oldg=-1,oldh=-1;
    Filter(){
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
        // These are exactly the pairs with no zero factor in either prefix gap.
        for(int a=0;a<P-g-h;a++)for(int b=g+h;b<P;b++){
            int d=D[g][a], e=D[h][a+g], H0=H[g][b], H1=H[h][b-g];
            int den=inv[g*H0*H1%P];
            int k=(g+h)*H0*e%P*den%P, l=h*d*e%P*den%P;
            cells.push_back({(unsigned char)a,(unsigned char)b,(unsigned char)k,
                             (unsigned char)l,(unsigned char)(H0*inv[d]%P)});
        }
    }
    bool has(G gaps) override{
        int s[6]={},J[6];
        for(int i=0;i<5;i++)s[i+1]=s[i]+gaps[i];
        for(int i=0;i<6;i++){
            int z=s[i]%2?P-1:1;
            for(int j=0;j<6;j++)if(i!=j)z=z*abs(s[i]-s[j])%P;
            J[i]=z;
        }
        int g=gaps[0],h=gaps[1];
        prefix(g,h);
        int r=J[0]*inv[J[1]]%P,t=J[2]*inv[J[1]]%P;
        if(!ready[r]){
            auto &bs=table[r];for(auto &v:bs)v.clear();
            int root[P];
            for(int q=0;q<P;q++)root[q]=q==r?P:g*r%P*inv[(r-q+P)%P]%P;
            for(auto c:cells){
                int y=(c.k+P*P-r*c.l)%P;
                if(y)bs[y].push_back({c.a,c.b,(unsigned char)root[c.q]});
            }
            ready[r]=true;
        }
        // z is the root of the normalized affine function; P means constant.
        for(auto c:table[r][t]){
            bool ok=true;
            for(int i=2;i<=4;i++){
                int d=D[gaps[i]][c.a+s[i]], h0=H[gaps[i]][c.b+P-s[i]];
                int l=c.z==P?1:s[i]-c.z, u=c.z==P?1:s[i+1]-c.z;
                if((J[i]*d*u-J[i+1]*h0*l)%P){ok=false;break;}
            }
            if(ok)return true;
        }
        return false;
    }
};
template<int P>unique_ptr<Base> makefilter(){return make_unique<Filter<P>>();}
using Factory=unique_ptr<Base>(*)();
void uniq(vector<K>& a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}

void block(int L,int U,const vector<Factory>& primes,bool baseline){
    vector<K> hits;
    vector<vector<long long>> counts(U+1,vector<long long>(primes.size()+1));
    vector<long long> visits(U+1);
    {
        auto f=primes[0]();
        G g;
        auto walk=[&](auto&& self,int i,int w,int odds)->void{
            if(i==5){
                if(w<L)return;
                K k=key(g),can=canonical(g);
                visits[w]+=(k==can);
                if(f->has(g))hits.push_back(can);
                return;
            }
            for(int x=1;w+x+4-i<=U;x++){
                int o=odds+(x&1);
                if(o>1 || w+x+2*(4-i)-(1-o)>U)continue;
                g[i]=x;self(self,i+1,w+x,o);
            }
        };
        walk(walk,0,0,0);
    }
    // A nonzero affine function mod p has at most one nodal zero.
    // A zero D alone forces a zero at the left node; H alone at the right.
    // Each factor string meets at most one D break and one H break (p>W).
    // If breaks are distinct their forced nodal zeros must coincide: the
    // H gap immediately precedes the D gap. Thus either the first two
    // gaps or the last two are regular. Reflection interchanges D and H.
    // Searching both orientations with regular prefix therefore loses nothing.
    uniq(hits);
    for(int w=L;w<=U;w++){assert(visits[w]==census(w));counts[w][0]=visits[w];}
    for(K k:hits)counts[span(unpack(k))][1]++;
    for(int j=1;j<(int)primes.size() && !hits.empty();j++){
        auto f=primes[j]();
        vector<K> both=hits;
        for(K k:hits){G g=unpack(k);reverse(g.begin(),g.end());both.push_back(key(g));}
        uniq(both);hits.clear();
        for(K k:both){G g=unpack(k);if(f->has(g))hits.push_back(canonical(g));}
        uniq(hits);
        for(K k:hits)counts[span(unpack(k))][j+1]++;
    }
    for(K k:hits){printf("UNRESOLVED");for(int x:unpack(k))printf(" %d",x);puts("");}
    if(baseline){
        long long known[4][5]={{116008,1843,24,1,0},{23256,432,10,0,0},
                               {130968,2319,34,0,0},{26248,501,12,0,0}};
        for(int w=L;w<=U;w++)for(int j=0;j<=4;j++)assert(counts[w][j]==known[w-L][j]);
        puts("Regular-prefix two-orientation check reproduced W=69..72.");
    }else{
        for(int w=L;w<=U;w++){
            printf("W %d total then survivors",w);
            for(auto x:counts[w])printf(" %lld",x);
            puts("");
        }
    }
    fflush(stdout);
}
int main(){
    auto start=chrono::steady_clock::now();
    block(69,72,{makefilter<73>,makefilter<79>,makefilter<83>,makefilter<89>},true);
    for(int l=73;l<=120;l+=4){
        int u=l+3;
        vector<Factory> ps;
        if(u<89)ps={makefilter<89>,makefilter<97>,makefilter<101>,makefilter<103>,makefilter<107>};
        else if(u<101)ps={makefilter<101>,makefilter<103>,makefilter<107>,makefilter<109>,makefilter<113>};
        else if(u<113)ps={makefilter<113>,makefilter<127>,makefilter<131>,makefilter<137>,makefilter<139>};
        else ps={makefilter<127>,makefilter<131>,makefilter<137>,makefilter<139>,makefilter<149>};
        block(l,u,ps,false);
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        printf("Completed through %d, elapsed %.1f\n",u,sec);fflush(stdout);
        if(sec>205)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "search")
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    subprocess.run([exe], check=True)
```

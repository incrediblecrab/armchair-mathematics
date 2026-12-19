```python
import itertools, math, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=25;
using U=unsigned;
using G=array<U,N>;
mt19937 rng(481125);
int pick(int n){return rng()%n;}
double unit(){return (rng()+0.5)/4294967296.;}
U bit(int i){return 1u<<i;}
bool red(const G& g,int i,int j){return (g[i]&bit(j))!=0;}
void setedge(G& g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
void deledge(G& g,int i,int j){g[i]&=~bit(j);g[j]&=~bit(i);}
vector<pair<int,int>> pairs_;
void saturate(G& g){
    int a=pick(300), b=pick(2)?1:299;
    for(int k=0;k<300;k++,a=(a+b)%300){
        auto [i,j]=pairs_[a];
        if(!(g[i]&g[j]))setedge(g,i,j);
    }
}
struct Score{int ap,shorter;};
Score score(const G& g){
    int L[N][11]={},H[N][11]={};
    for(int i=0;i<N;i++)L[i][0]=H[i][0]=1;
    Score res={0,0};
    for(int d=1;d<N;d++){
        for(int i=0,j=d;j<N;i++,j++){
            if(!red(g,i,j)){
                for(int t=10;t>=1;t--){
                    H[i][t]=H[i+1][t]+L[i][t-1];
                    L[i][t]+=H[i+1][t-1];
                }
            }else{
                for(int t=1;t<=10;t++)H[i][t]=H[i+1][t];
            }
        }
        res.ap+=L[N-1-d][10]; res.shorter+=L[N-1-d][9];
    }
    return res;
}
// Return an actual ten-edge blue alternating path, choosing among feasible skips.
vector<pair<int,int>> path(const G& g){
    int L[N][N]={},H[N][N]={};
    for(int d=1;d<N;d++)for(int i=0,j=d;j<N;i++,j++){
        L[i][j]=L[i][j-1];H[i][j]=H[i+1][j];
        if(!red(g,i,j)){
            L[i][j]=max(L[i][j],1+H[i+1][j]);
            H[i][j]=max(H[i][j],1+L[i][j-1]);
        }
    }
    vector<int> starts;
    for(int i=0;i<N;i++)if(L[i][N-1]>=10)starts.push_back(i);
    if(starts.empty())return {};
    int i=starts[pick(starts.size())],j=N-1;
    vector<pair<int,int>> p;
    for(int t=10;t;t--){
        bool hi=(t%2==1);
        while(true){
            bool take=!red(g,i,j) && (hi?L[i][j-1]:H[i+1][j])>=t-1;
            bool skip=(hi?H[i+1][j]:L[i][j-1])>=t;
            if(take && (!skip || pick(2)))break;
            if(hi)i++;else j--;
        }
        p.emplace_back(i,j);
        if(hi)j--;else i++;
    }
    return p;
}
G reorder(const G& g,int i,int j,int kind){
    array<int,N> a; for(int k=0;k<N;k++)a[k]=k;
    if(kind==0)swap(a[i],a[j]);
    else if(kind==1){int x=a[i];a.erase; /*placeholder*/}
    else reverse(a.begin()+min(i,j),a.begin()+max(i,j)+1);
    G h={};
    for(auto [u,v]:pairs_)if(red(g,a[u],a[v]))setedge(h,u,v);
    return h;
}
G propose(const G& g){
    G h=g;
    int x=pick(100),i=pick(N),j=(i+1+pick(N-1))%N;
    if(x<33){
        if(pick(3)==0)j=(i+1)%N;
        return reorder(g,i,j,pick(5)<3?0:1+pick(2));
    }
    if(x<49){
        for(int k=0;k<N;k++)if(red(h,i,k))deledge(h,i,k);
        if(x<45){
            for(int k=0;k<N;k++)if(red(h,j,k))setedge(h,i,k);
        }else{
            array<int,N> a;for(int k=0;k<N;k++)a[k]=k;
            shuffle(a.begin(),a.end(),rng);
            for(int k:a)if(k!=i && !(h[i]&h[k]))setedge(h,i,k);
        }
    }else{
        if(x>=71){
            auto p=path(g); if(p.empty())return g;
            auto e=p[pick(p.size())];i=e.first;j=e.second;
        }else{
            while(red(h,i,j)){i=pick(N);j=(i+1+pick(N-1))%N;}
        }
        U common=h[i]&h[j];
        int mode=pick(3);
        while(common){int k=__builtin_ctz(common);common&=common-1;
            deledge(h,mode==0?i:mode==1?j:pick(2)?i:j,k);
        }
        setedge(h,i,j);
    }
    saturate(h);return h;
}
int main(){
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)pairs_.emplace_back(i,j);
    shuffle(pairs_.begin(),pairs_.end(),rng);
    const char* w="1661313604324400057575722";
    G seed={};
    for(auto [i,j]:pairs_){int d=(w[i]-w[j]+8)%8;if(d==1||d==4||d==7)setedge(seed,i,j);}
    if(score(seed).ap!=57)return 2;
    G best=seed;Score bs=score(best);
    using clk=chrono::steady_clock;
    auto start=clk::now();int runs=0;long long moves=0;
    while(chrono::duration<double>(clk::now()-start).count()<224 && bs.ap){
        G g;
        switch(runs%5){
            case 0:g=best;break;
            case 1:g=seed;break;
            case 2:{
                g={};array<int,N> a;for(int k=0;k<N;k++)a[k]=k/5;
                if(pick(2))shuffle(a.begin(),a.end(),rng);
                for(auto [i,j]:pairs_){int d=(a[i]-a[j]+5)%5;if(d==1||d==4)setedge(g,i,j);}
                break;
            }
            case 3:g={};saturate(g);break;
            default:g=best;for(int k=0;k<12;k++)g=propose(g);
        }
        Score s=score(g);
        double tie=0.07*unit();
        auto cost=[&](Score a){return log1p(a.ap)+tie*log1p(a.shorter);};
        double e=cost(s), heat=0.10+unit()*0.32;
        int steps=5000+pick(6000);
        for(int it=0;it<steps && bs.ap;it++){
            G h=propose(g);moves++;
            if(h==g)continue;
            Score z=score(h);double f=cost(z);
            if(z.ap<bs.ap || (z.ap==bs.ap && z.shorter<bs.shorter)){
                best=h;bs=z;
                printf("best %d AP11, %d AP10 at move %lld\n",bs.ap,bs.shorter,moves);fflush(stdout);
            }
            double tmp=heat*(1.025-double(it)/steps);
            if(f<=e || unit()<exp((e-f)/tmp)){g=h;s=z;e=f;}
        }
        runs++;
    }
    printf("runs %d moves %lld\nMASK",runs,moves);
    for(auto r:best)printf(" %x",r);
    printf("\n");
}
'''.replace('int x=a[i];a.erase; /*placeholder*/',
            'if(i<j)rotate(a.begin()+i,a.begin()+i+1,a.begin()+j+1);'
            'else rotate(a.begin()+j,a.begin()+i,a.begin()+i+1);')

with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-o",str(p/"search"),str(p/"s.cpp")], check=True)
    out = subprocess.check_output([str(p/"search")], text=True, timeout=250)
print(out, flush=True)
rows = [int(x,16) for x in out.split("MASK")[1].split()]
V = range(25)
red = {(i,j) for i,j in itertools.combinations(V,2) if rows[i]>>j & 1}
assert all((rows[j]>>i & 1)==((i,j) in red) for i,j in itertools.combinations(V,2))
tri = sum((a,b) in red and (a,c) in red and (b,c) in red for a,b,c in itertools.combinations(V,3))
addable = sum(not (rows[i]&rows[j]) for i,j in itertools.combinations(V,2) if (i,j) not in red)
blue = [[(i,j) not in red for j in V] for i in V]
ap = 0
hits = [0]*25
for s in itertools.combinations(V,11):
    a,b,c,d,e,f,g,h,i,j,k = s
    if (blue[a][k] and blue[b][k] and blue[b][j] and blue[c][j] and blue[c][i]
        and blue[d][i] and blue[d][h] and blue[e][h] and blue[e][g] and blue[f][g]):
        ap += 1
        for u in s: hits[u] += 1
print("independent census:", math.comb(25,3), "triples,", tri, "red triangles;",
      math.comb(25,11), "11-subsets,", ap, "blue AP11;", addable, "addable red edges")
print("AP11 incidence by vertex:", hits)
if ap==tri==0:
    print("red edges (1-based):", [(i+1,j+1) for i,j in sorted(red)])
```

```python
import shutil, subprocess, tempfile
from pathlib import Path

# Combine the two complementary tests on the SAME H, rather than adding
# their coverage counts. First allow 0..4 reserved half-terms on H,
# including odd counts. For any H still open, run exact decrement-and-flow
# searches on its upgrades Q. Use any certified subset of upgrades to
# prune the entire interval of supersets, subject to |H union Q|<=18.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using M=array<int,25>;using V=array<int,5>;
using F=array<U,19>;using Bits=array<U,5>;
const K ALL=(1u<<25)-1;
const int A[5]={0,3,5,6,7};
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
int lab(int k){return 64+8*A[k/5]+A[k%5];}
long long C(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
chrono::steady_clock::time_point start;
int h,budget;K H;long long finished,labeled,baseN,polyN,flowN,checks,nodes,lights[2];
void tick(){
    if((++checks&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
        printf("PARTIAL h=%d finished H-orbits=%lld labeled H=%lld; current H=%u; upgrade nodes=%lld\n",
               h,finished,labeled,H,nodes);exit(0);
    }
}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}return x;
}
F packets(K z){
    F f={1};int n=0;for(;z;z-=bit(z)){int a=lab(ix(z))&63;++n;
        for(int w=n;w;--w)f[w]|=shift(f[w-1],a);}
    return f;
}
struct Lin{
    int p[7]={};K repr[7]={};vector<K> dep;
    Lin(K z){for(;z;z-=bit(z)){
        K v=bit(z);int a=lab(ix(v));
        while(a){int j=31-__builtin_clz(a);if(!p[j]){p[j]=a;repr[j]=v;break;}
            a^=p[j];v^=repr[j];}
        if(!a)dep.push_back(v);
    }}
    bool solve(int a,K&v){v=0;while(a){int j=31-__builtin_clz(a);
        if(!p[j])return false;a^=p[j];v^=repr[j];}return true;}
};
void digits(K z,int&lo,int&mid,int&hi){
    lo=mid=hi=0;for(;z;z-=bit(z)){int a=lab(ix(z));hi^=lo&mid&a;mid^=lo&a;lo^=a;}
}
struct Test{
    int d,J,W,N;Bits ev[14][64]={};
    Test(int d):d(d),J((22+4*d)/4){
        N=0;for(int i=0;i<=d;i++)for(int s=0;s<64;s++)if(i+pc(s)<=d){
            for(int j=0;j<=J;j++)if((j&i)==i)for(int a=0;a<64;a++)if((a&s)==s)
                ev[j][a][N/64]|=1ull<<(N%64);++N;
        }
        W=(N+63)/64;assert(W<=5&&J<14);
    }
    bool check(const F&f){
        if(f[12]&1)return true;
        Bits p[320]={};
        for(int j=1;j<=J;j++){
            U bad=j<=12?~f[12-j]:~0ull;
            for(;bad;bad&=bad-1){
                Bits r=ev[j][__builtin_ctzll(bad)];
                for(int w=W-1;w>=0;--w)while(r[w]){
                    int k=64*w+63-__builtin_clzll(r[w]);if(!k)return false;
                    if(!p[k][w]){p[k]=r;goto inserted;}
                    for(int i=0;i<=w;i++)r[i]^=p[k][i];
                }
                inserted:;
            }
        }
        Bits sol={1};
        auto eval=[&](const Bits&r){int t=0;for(int w=0;w<W;w++)t^=__builtin_parityll(r[w]&sol[w]);return t;};
        for(int k=1;k<N;k++)if(eval(p[k]))sol[k/64]|=1ull<<(k%64);
        assert(eval(ev[0][0]));
        for(int j=1;j<=J;j++){
            U z=j<=12?~f[12-j]:~0ull;for(;z;z&=z-1)assert(!eval(ev[j][__builtin_ctzll(z)]));
        }
        return true;
    }
};
bool polynomial(Test&t){
    F f=packets(H);if(t.check(f))return true;
    Lin l(H);int count=1<<l.dep.size();
    // A reserved profile decomposes uniquely as 1_P+2*1_V+4*1_W,
    // where W is disjoint from P union V but P and V may overlap.
    // First try P empty (the former 0/2/4 test).
    for(int stage=0;stage<2;stage++){
        K P=0;
        for(int i=0;i<(stage?count:1);i++){
            if(i)P^=l.dep[ix(i)];
            if(stage&&!P)continue;
            int p0,p1,p2;digits(P,p0,p1,p2);assert(p0==0);
            K v;if(!l.solve(p1,v))continue;
            for(int j=0;j<count;j++){
                if(j)v^=l.dep[ix(j)];
                int v0,v1,v2;digits(v,v0,v1,v2);assert(v0==p1);
                int n=pc(P)+2*pc(v);assert(!(n%4));
                int a=(p2^v1^(p1&v0))&63;K rem=H&~(P|v);F g=packets(rem);
                for(int w=0;w<=pc(rem);w++)f[n/4+w]|=shift(g[w],a);
            }
        }
        if(t.check(f))return true;
    }
    return false;
}
struct Margin{V v;array<int,32>s;};
struct Flow{
    int q,n;vector<Margin> ms;vector<vector<U>> tab[5];
    void gen(V a,int i,int left){
        if(i==5){if(!left){Margin m={a,{}};for(K s=1;s<32;s++)m.s[s]=m.s[s-bit(s)]+a[ix(s)];
            ms.push_back(m);}return;}
        for(int x=a[i];x<=left;x+=q){V v=a;v[i]=x;gen(v,i+1,left-x);}
    }
    Flow(int q):q(q),n(6*q){
        for(int t=0;t<q;t++)gen({(q-t)%q,t,t,t,(2*q-2*t)%q},0,n);
        auto cost=[&](V a){int s=0;for(int x:a)s+=(5*x-n)*(5*x-n);return s;};
        stable_sort(ms.begin(),ms.end(),[&](auto&a,auto&b){return cost(a.v)<cost(b.v);});
        assert(ms.size()<2048);
        for(int i=0;i<5;i++){
            tab[i].assign(n+1,vector<U>((ms.size()+63)/64));
            for(unsigned k=0;k<ms.size();k++)for(int x=ms[k].v[i];x<=n;x++)
                tab[i][x][k/64]|=1ull<<(k%64);
        }
    }
    int eligible(V a,int*out){int k=0;for(int&x:a)x=min(n,x);
        for(unsigned w=0;w<tab[0][0].size();w++){
            U z=tab[0][a[0]][w];for(int i=1;i<5;i++)z&=tab[i][a[i]][w];
            for(;z;z&=z-1)out[k++]=64*w+__builtin_ctzll(z);
        }return k;
    }
    bool find(const M&u,M*y=nullptr){
        tick();V a={},b={};for(int k=0;k<25;k++){a[k/5]+=u[k];b[k%5]+=u[k];}
        int R[2048],C[2048],nr=eligible(a,R);if(!nr)return false;
        int nc=eligible(b,C);if(!nc)return false;
        int s[32][5]={};for(K i=1;i<31;i++)for(int j=0;j<5;j++)s[i][j]=s[i-bit(i)][j]+u[5*ix(i)+j];
        for(int j=0;j<nc;j++){
            auto&c=ms[C[j]].v;int lim[32]={};for(int i=1;i<31;i++)for(int k=0;k<5;k++)lim[i]+=min(c[k],s[i][k]);
            for(int i=0;i<nr;i++){auto&r=ms[R[i]];int t=1;while(t<31&&r.s[t]<=lim[t])++t;
                if(t==31){if(y)extract(u,r.v,c,*y);return true;}
            }
        }return false;
    }
    void extract(const M&u,const V&r,const V&c,M&y){
        int a[12][12]={};for(int i=0;i<5;i++){a[10][i]=r[i];a[i+5][11]=c[i];
            for(int j=0;j<5;j++)a[i][5+j]=u[5*i+j];}
        for(int sent=0;sent<n;){
            int p[12],que[12]={10},end=1;fill(p,p+12,-1);p[10]=10;
            for(int i=0;i<end&&p[11]<0;i++)for(int j=0;j<12;j++)
                if(p[j]<0&&a[que[i]][j]){p[j]=que[i];que[end++]=j;}
            assert(p[11]>=0);int w=n-sent;
            for(int j=11;j!=10;j=p[j])w=min(w,a[p[j]][j]);
            for(int j=11;j!=10;j=p[j]){a[p[j]][j]-=w;a[j][p[j]]+=w;}sent+=w;
        }
        int count=0,s[6]={};
        for(int k=0;k<25;k++){int x=y[k]=a[5+k%5][k/5];assert(x>=0&&x<=u[k]);count+=x;
            for(int j=0;j<6;j++)s[j]+=x*((lab(k)>>j)&1);}
        assert(count==n);for(int x:s)assert(!(x%q));
    }
};
Flow half(8),full(16);K failD;
bool branch(M&u,K D,int left,unordered_set<K>&done){
    if(!done.insert(D).second)return true;
    M y;if(!half.find(u,left?&y:nullptr)){failD=D;return false;}
    if(left)for(int k=0;k<25;k++)if(!(D>>k&1)&&u[k]&&y[k]==u[k]){
        --u[k];bool ok=branch(u,D|(1u<<k),left-1,done);++u[k];if(!ok)return false;
    }
    return true;
}
bool robust(M u,int d){M v=u;for(int&x:v)if(x)--x;
    if(half.find(v))return true;unordered_set<K>done;return branch(u,0,d,done);}
M caps(K Q){M u={};for(int k=0;k<25;k++){
    bool a=H>>k&1,b=Q>>k&1;u[k]=4*a+2*b+(a||b);
}return u;}
unordered_map<K,bool> memo;
bool ok(K q){auto it=memo.find(q);if(it!=memo.end())return it->second;
    bool res=robust(caps(q),budget);memo.emplace(q,res);return res;}
void failure(const M&u,K S){
    K D=failD;while(pc(D)<budget)D|=bit(S&~D);
    M m={},x,v=u;int n=0;for(K t=S;t;t-=bit(t)){int i=ix(t);v[i]-=int(D>>i&1);n+=(m[i]=2*v[i]+1);}
    assert(n==186&&!half.find(v));
    printf("Even hypothesis false, b=%d, M*:",(budget+66)/2);for(int z:m)printf(" %d",z);puts("");
    if(full.find(m,&x)){printf("Unrestricted 96-witness:");for(int z:x)printf(" %d",z);puts("");}
    else{
        long long pairs=0;int mingap=100;
        for(auto&r:full.ms)for(auto&c:full.ms){
            int gap=0;for(K s=1;s<32;s++){int rhs=0;
                for(int j=0;j<5;j++){int z=0;for(K t=s;t;t-=bit(t))z+=m[5*ix(t)+j];rhs+=min(z,c.v[j]);}
                gap=max(gap,r.s[s]-rhs);}
            assert(gap>0);mingap=min(mingap,gap);pairs++;
        }
        printf("N96=0; violated cuts for all %lld margin pairs, minimum positive gap=%d\n",pairs,mingap);
    }
    exit(0);
}
void finish(M&u,K S,K avail,int left){
    if(!left){lights[budget/2-1]++;if(!robust(u,budget))failure(u,S);return;}
    for(;pc(avail)>=left;avail-=bit(avail)){
        K z=bit(avail);u[ix(z)]=1;finish(u,S|z,avail-z,left-1);u[ix(z)]=0;
    }
}
void cover(K yes,K free,int target){
    nodes++;int need=target-pc(yes),room=18-pc(H|yes);
    int inside=pc(free&H),outside=pc(free&~H),possible=inside+min(room,outside);
    if(need>possible)return;
    if(need==possible){yes|=free&H;free&=~H;if(outside<=room){yes|=free;free=0;}}
    if(pc(H|yes)==18)free&=H;
    if(ok(yes))return;
    if(pc(yes)==target){M u=caps(yes);K S=H|yes;finish(u,S,ALL^S,18-pc(S));return;}
    // Shrink a robust upper bound to a small sufficient set of free
    // upgrades. A bad extension must omit at least one of these.
    K extra=free;
    if(ok(yes|free)){
        for(K t=free;t;t-=bit(t)){K z=bit(t);if(ok(yes|(extra^z)))extra^=z;}
    }else{
        // Nonrobust even at the upper bound: split on one bit both ways.
        K z=bit(free);assert(z);cover(yes,free^z,target);cover(yes|z,free^z,target);return;
    }
    assert(extra);
    for(K t=extra;t;t-=bit(t)){
        K z=bit(t);free^=z;cover(yes,free,target);yes|=z;
        if(pc(yes)>=target||pc(H|yes)>18)break;
    }
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);start=chrono::steady_clock::now();
    vector<M> perms;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        M p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];perms.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    for(h=13;h>=9;h--){
        Test test((84-4*h-22)/4);
        finished=labeled=baseN=polyN=flowN=nodes=lights[0]=lights[1]=0;
        vector<bool> seen(1u<<25);
        for(H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perms){K z=0;for(K t=H;t;t-=bit(t))z|=1u<<p[ix(t)];
                    if(!seen[z]){seen[z]=true;w++;}}
                if(polynomial(test))polyN+=w;
                else if(robust(caps(0),4))baseN+=w;
                else{
                    for(int b:{34,35}){budget=2*b-66;memo.clear();cover(0,ALL,b-2*h);}
                    flowN+=w;
                }
                finished++;labeled+=w;tick();
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(labeled==C(25,h)&&polyN+baseN+flowN==labeled);
        printf("CLOSED h=%d orbits=%lld labeled H=%lld: polynomial=%lld robust baseline=%lld needed upgrades=%lld nodes=%lld\n",
            h,finished,labeled,polyN,baseN,flowN,nodes);
        for(int b:{34,35})printf(" b=%d labeled (support,B)=%lld explicit light tests on representatives=%lld\n",
            b,C(25,18)*C(18,h)*C(18,b-2*h),lights[b-34]);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_combined_") as td:
    src, exe = Path(td, "combined.cpp"), Path(td, "combined")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

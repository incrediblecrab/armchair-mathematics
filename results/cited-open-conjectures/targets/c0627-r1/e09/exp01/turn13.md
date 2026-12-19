```python
import shutil, subprocess, tempfile
from pathlib import Path

# Reuse the two deleted residual terms as reserve terms. For each H missed
# by the endpoint test, determine which extra pairs make its completion
# polynomial work. A pair i,j can be used if the original residual total
# minus g_i+g_j is NOT a two-term sum modulo 4: this excludes the top
# residual layer. Test every total on both axes, without assuming that
# the pair giving a successful polynomial also excludes that layer.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using F=array<U,14>;using Bits=array<U,5>;
const K ALL=(1u<<25)-1;const int A[5]={0,3,5,6,7};
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
int lab(int k){return 64+8*A[k/5]+A[k%5];}
long long C(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}return x;
}
F unite(F f,const F&g){for(int i=0;i<14;i++)f[i]|=g[i];return f;}
U poss[14];
void low(){
    fill(poss,poss+14,~0ull);
    for(int j:{1,2}){
        using V=array<int,5>;vector<V> m[8];V r={};
        auto gen=[&](auto&&self,int i,int n)->void{
            if(i==5){if(n)return;int a=0;
                for(int l=0;l<3;l++){int s=0;for(int k=0;k<5;k++)if(A[k]>>l&1)s+=r[k];
                    if(s%4)return;a|=((s/4)&1)<<l;}m[a].push_back(r);return;}
            for(int z=0;z<=n;z++){r[i]=z;self(self,i+1,n-z);}
        };gen(gen,0,4*j);U f=0;
        for(int x=0;x<8;x++)for(int y=0;y<8;y++){
            bool ok=false;
            for(V r:m[x]){sort(r.rbegin(),r.rend());for(auto&c:m[y]){
                int lhs=0,i=0;for(;i<5;i++){lhs+=r[i];int rhs=0;for(int z:c)rhs+=min(3*(i+1),z);
                    if(lhs>rhs)break;}if(i==5){ok=true;break;}
            }if(ok)break;}
            if(ok)f|=1ull<<(8*x+y);
        }poss[j]=f;
    }
    assert(!poss[1]&&__builtin_popcountll(poss[2])==51);
}
struct Test{
    int d,J,N,W;Bits ev[14][64]={};
    Test(int d):d(d),J((22+4*d)/4){
        N=0;for(int i=0;i<=d;i++)for(int b=0;b<64;b++)if(i+pc(b)<=d){
            for(int j=0;j<=J;j++)if((j&i)==i)for(int a=0;a<64;a++)if((a&b)==b)
                ev[j][a][N/64]|=1ull<<(N%64);
            N++;
        }W=(N+63)/64;assert(W<=5);
    }
    bool check(const F&f){
        if(f[12]&1)return true;Bits p[320]={};
        for(int j=2;j<J;j++)for(U bad=poss[j]&~f[12-j];bad;bad&=bad-1){
            Bits r=ev[j][__builtin_ctzll(bad)];
            for(int w=W-1;w>=0;--w)while(r[w]){
                int k=64*w+63-__builtin_clzll(r[w]);if(!k)return false;
                if(!p[k][w]){p[k]=r;goto inserted;}
                for(int i=0;i<=w;i++)r[i]^=p[k][i];
            }
            inserted:;
        }
        Bits sol={1};
        auto eval=[&](const Bits&r){int t=0;for(int w=0;w<W;w++)t^=__builtin_parityll(r[w]&sol[w]);return t;};
        for(int k=1;k<N;k++)if(eval(p[k]))sol[k/64]|=1ull<<(k%64);
        assert(eval(ev[0][0]));
        for(int j=2;j<J;j++)for(U z=poss[j]&~f[12-j];z;z&=z-1)
            assert(!eval(ev[j][__builtin_ctzll(z)]));
        return true;
    }
};
F packets(K H){
    F f={1};int h=0;for(;H;H-=bit(H)){int a=lab(ix(H))&63;++h;
        for(int j=h;j;j--)f[j]|=shift(f[j-1],a);}
    return f;
}
struct Local{
    struct Data{int lo=0,mid=0,hi=0,n=0;F sums={};};
    vector<Data> v;vector<int> by[128];int all;
    Local(K H):v(1u<<pc(H)),all(int(v.size())-1){
        int labels[12],n=0;for(K t=H;t;t-=bit(t))labels[n++]=lab(ix(t));
        v[0].sums[0]=1;by[0].push_back(0);
        for(int s=1;s<=all;s++){
            auto&p=v[s&(s-1)];auto&x=v[s];int a=labels[ix(s)];
            x.lo=p.lo^a;x.mid=p.mid^(p.lo&a);x.hi=p.hi^(p.mid&p.lo&a);x.n=p.n+1;
            x.sums[0]=1;for(int j=1;j<=x.n;j++)x.sums[j]=p.sums[j]|shift(p.sums[j-1],a&63);
            by[x.lo].push_back(s);
        }
    }
    F exact(int n,int lo,int mid){
        F out={};for(int P:by[lo]){
            auto&p=v[P];int m=p.mid^mid^lo,hi=p.hi^((p.mid&mid)|((p.mid^mid)&lo));
            for(int V:by[m]){
                auto&z=v[V];auto&rem=v[all^(P|V)];int l=n+p.n+2*z.n;assert(l%4==0);
                int a=(hi^z.mid^m)&63;
                for(int w=0;w<=rem.n;w++)out[l/4+w]|=shift(rem.sums[w],a);
            }
        }return out;
    }
};
int pairid[5][5];
vector<K> patterns;
void initpatterns(){
    int vals[15],n=0;auto encode=[](int a){return (a&1)+2*(a&2)+4*(a&4);};
    auto plus=[](int x,int y){int z=0;for(int k:{0,2,4})z|=((((x>>k)+(y>>k))&3)<<k);return z;};
    for(int i=0;i<5;i++)for(int j=i;j<5;j++){
        pairid[i][j]=pairid[j][i]=n;vals[n++]=plus(encode(A[i]),encode(A[j]));
    }
    vector<K> tmp;for(int t=0;t<64;t++){
        K p=0;for(int i=0;i<15;i++)for(int j=0;j<15;j++)if(plus(vals[i],vals[j])==t)p|=1u<<i;
        for(int omit=0;omit<5;omit++){bool escape=false;
            for(int i=0;i<5;i++)for(int j=i;j<5;j++)if(i!=omit&&j!=omit&&!(p>>pairid[i][j]&1))escape=true;
            assert(escape);
        }
        tmp.push_back(p);
    }
    sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
    for(K p:tmp){bool maximal=true;for(K q:tmp)if(p!=q&&(p&~q)==0)maximal=false;
        if(maximal)patterns.push_back(p);}
    printf("Inclusion-maximal two-sum obstruction patterns per axis: %zu\n",patterns.size());
}
struct Family{
    K H,good[25]={},edge[25],dbl;int h,d,q;
    Family(K H,Local&L,F base,Test&T):H(H),h(pc(H)){
        F one[25];bool s[25];
        for(int i=0;i<25;i++){
            one[i]=unite(base,L.exact(1,lab(i),0));s[i]=T.check(one[i]);
        }
        for(int i=0;i<25;i++)for(int j=i;j<25;j++){
            int a=lab(i),b=lab(j);
            if(s[i]||s[j]||T.check(unite(unite(one[i],one[j]),L.exact(2,a^b,a&b)))){
                good[i]|=1u<<j;good[j]|=1u<<i;
            }
        }
    }
    unordered_set<K> dead;
    bool clique(K e){
        int outside=18-h;
        if(h-pc(e&H)+max(0,outside-pc(e&~H))>d)return false;
        if(pc(dbl&e&H)+min(outside,pc(dbl&e&~H))<q)return false;
        if(dead.count(e))return false;
        int best=-1,deg=0;
        for(K t=e;t;t-=bit(t)){int i=ix(t),v=pc(edge[i]&e);if(v>deg){deg=v;best=i;}}
        if(!deg)return true;
        // An independent set either omits this cell or omits all its neighbours.
        if(clique(e^(1u<<best))||clique(e&~edge[best]))return true;
        dead.insert(e);return false;
    }
    bool survives(K r,K c){
        dbl=ALL;fill(edge,edge+25,0);
        for(int i=0;i<25;i++)for(K t=good[i];t;t-=bit(t)){
            int j=ix(t);
            if((r>>pairid[i/5][j/5]&1)&&(c>>pairid[i%5][j%5]&1))continue;
            if(i==j)dbl&=~(1u<<i);else edge[i]|=1u<<j;
        }
        dead.clear();return clique(ALL);
    }
    bool open(int b){
        d=2*b-66;q=b-2*h;vector<K> rows,cols;
        for(K r:patterns)if(survives(r,32767))rows.push_back(r);
        if(rows.empty())return false;
        for(K c:patterns)if(survives(32767,c))cols.push_back(c);
        for(K r:rows)for(K c:cols)if(survives(r,c))return true;
        return false;
    }
};
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);low();initpatterns();
    using V=array<int,5>;vector<array<int,25>> perm;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        array<int,25>p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
        perm.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    auto start=chrono::steady_clock::now();
    for(int h:{11,10,9}){
        Test T(15-h);vector<bool>seen(1u<<25);long long old=0,newly[2]={},left[2]={},orb[2]={},visited=0;
        K first[2]={};
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perm){K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}}
                if(T.check(packets(H)))old+=w;
                else{
                    Local L(H);F f=L.exact(0,0,0);
                    if(T.check(f))old+=w;
                    else{
                        Family fam(H,L,f,T);
                        for(int j=0;j<2;j++)if(fam.open(34+j)){
                            left[j]+=w;orb[j]++;if(!first[j])first[j]=H;
                        }else newly[j]+=w;
                    }
                }
                visited+=w;
                if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d labeled H visited=%lld baseline=%lld\n",h,visited,old);
                    for(int j=0;j<2;j++)printf(" b=%d newly=%lld open=%lld first_open=%u\n",34+j,newly[j],left[j],first[j]);
                    return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        for(int j=0;j<2;j++){
            assert(old+newly[j]+left[j]==C(25,h));
            long long per=C(25-h,18-h)*C(18,34+j-2*h);
            printf("h=%d b=%d baseline=%lld newly=%lld open H=%lld open orbits=%lld first_open=%u; "
                   "certified %lld / %lld labeled (support,B)\n",h,34+j,old,newly[j],left[j],orb[j],
                   first[j],(old+newly[j])*per,C(25,h)*per);
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_pairtrim_") as td:
    src, exe = Path(td, "pairtrim.cpp"), Path(td, "pairtrim")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

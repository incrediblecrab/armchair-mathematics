```python
import shutil, subprocess, tempfile
from pathlib import Path

# Relax one of the seven mod-4 conditions in the residual polynomial.
# The seven low bits must vanish; the seven second bits may be 0 or v.
# This costs degree 7+2*6=19 rather than 21. Using all N=84-4h
# residual terms permits degree 16-h in the divided targets, one more
# than before. The two cosets may use different polynomials provided
# their difference has degree <=15-h (the coset selector costs 2).
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using F=array<U,14>;
const int A[5]={0,3,5,6,7};const K ALL=(1u<<25)-1;
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
int lab(int k){return 64+8*A[k/5]+A[k%5];}
long long C(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int s=1<<ix(a);U m=lo[ix(a)];x=((x&m)<<s)|((x>>s)&m);}return x;
}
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
    F exact(int g){
        F out={};for(int P:by[0]){
            auto&p=v[P];for(int V:by[p.mid^g]){
                auto&z=v[V];auto&rem=v[all^(P|V)];int l=p.n+2*z.n;assert(l%4==2*(g>>6));
                int a=(p.hi^z.mid^(p.mid&z.lo))&63;
                for(int w=0;w<=rem.n;w++)out[l/4+w]|=shift(rem.sums[w],a);
            }
        }return out;
    }
};
// Exact possible divided targets of residuals at small lengths under
// uniform cell cap 3; elsewhere use the safe upper bound of all targets.
U poss[54][128];
void low(){
    for(auto&row:poss)fill(row,row+128,~0ull);
    using V=array<int,5>;
    for(int n=0;n<=10;n+=2){
        fill(poss[n],poss[n]+128,0);
        vector<V> mar[64];V r={};
        auto gen=[&](auto&&self,int i,int left)->void{
            if(i==5){if(left)return;int v=0;
                for(int j=0;j<3;j++){int s=0;for(int k=0;k<5;k++)if(A[k]>>j&1)s+=r[k];
                    if(s&1)return;v|=((s>>1)&1)<<j;v|=((s>>2)&1)<<(3+j);}
                mar[v].push_back(r);return;}
            for(int x=0;x<=left;x++){r[i]=x;self(self,i+1,left-x);}
        };gen(gen,0,n);
        for(int x=0;x<64;x++)for(int y=0;y<64;y++){
            bool ok=false;
            for(V r:mar[x]){
                sort(r.rbegin(),r.rend());
                for(const V&c:mar[y]){
                    int lhs=0,i=0;for(;i<5;i++){
                        lhs+=r[i];int rhs=0;for(int z:c)rhs+=min(3*(i+1),z);
                        if(lhs>rhs)break;
                    }
                    if(i==5){ok=true;break;}
                }
                if(ok)break;
            }
            if(ok)poss[n][((n&2)<<5)|((x&7)<<3)|(y&7)]|=1ull<<((x&56)|(y>>3));
        }
    }
    assert(!poss[4][0]&&__builtin_popcountll(poss[8][0])==51);
}
using Bits=array<U,10>;
struct Basis{
    array<Bits,640> p={};int W;
    Basis(int w):W(w){}
    bool insert(Bits r){
        for(int w=W-1;w>=0;--w)while(r[w]){
            int k=w*64+63-__builtin_clzll(r[w]);if(!k)return false;
            if(!p[k][w]){p[k]=r;return true;}
            for(int i=0;i<=w;i++)r[i]^=p[k][i];
        }
        return true;
    }
    Bits solution(int N){
        Bits sol={1};
        for(int k=1;k<N;k++){
            int t=0;for(int w=0;w<W;w++)t^=__builtin_parityll(p[k][w]&sol[w]);
            if(t)sol[k/64]|=1ull<<(k%64);
        }return sol;
    }
};
struct Test{
    int h,d,n,N=0,W;bool relaxed;Bits ev[2][14][64]={};
    Test(int h,bool relax):h(h),d(15-h+int(relax)),n(84-4*h),relaxed(relax){
        for(int e=0;e<=int(relax);e++)for(int i=0;i<=d-e;i++)for(int m=0;m<64;m++)if(i+pc(m)<=d-e){
            assert(N<640);
            for(int side=e;side<2;side++)for(int j=0;j<14;j++)if((j&i)==i)
                for(int a=0;a<64;a++)if((a&m)==m)ev[side][j][a][N/64]|=1ull<<(N%64);
            N++;
        }
        W=(N+63)/64;assert(W<=10);
    }
    template<class Fn> bool visit(const F&f,int g,Fn use){
        int e=g>>6,v=g&63;
        for(int j=0;4*j+2*e<=n;j++){
            int len=4*j+2*e;if(!len)continue;
            // In the old baseline, two terms are trimmed to eliminate
            // the (n-4)-term layer, using the frequent-axis pair lemma.
            if(!relaxed&&len>=n-4)break;
            int w=12-j-e;
            U good=(w>=0&&w<14)?shift(f[w],v):0;
            for(U bad=poss[len][g]&~good;bad;bad&=bad-1)
                if(!use(ev[!!g][j][__builtin_ctzll(bad)]))return false;
        }
        return true;
    }
    bool check(Basis&b,const F&f,int g){return visit(f,g,[&](const Bits&r){return b.insert(r);});}
    void verify(const F&f,int g,const Bits&sol){
        assert(sol[0]&1);bool ok=visit(f,g,[&](const Bits&r){
            int p=0;for(int w=0;w<W;w++)p^=__builtin_parityll(r[w]&sol[w]);return !p;
        });assert(ok);
    }
    bool baseline(const F&f){
        if(f[12]&1)return true;Basis b(W);if(!check(b,f,0))return false;
        verify(f,0,b.solution(N));return true;
    }
};
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);low();
    vector<array<int,25>> perm;array<int,5>a={0,1,2,3,4};
    do{array<int,5>b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        array<int,25>p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
        perm.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    vector<int> dirs;for(int w=1;w<=7;w++)for(int g=1;g<128;g++)if(pc(g)==w)dirs.push_back(g);
    auto start=chrono::steady_clock::now();
    for(int h:{11,10,9}){
        Test old(h,false),more(h,true);vector<bool>seen(1u<<25);
        long long hist[4]={},orb[4]={},trials=0;K first=0;bool example=false;
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perm){K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}}
                int bin=0;
                if(!old.baseline(packets(H))){
                    Local l(H);F f=l.exact(0);
                    if(!old.baseline(f)){
                        Basis b(more.W);
                        if(!more.check(b,f,0))bin=2;
                        else{
                            bin=3;
                            for(int g:dirs){
                                F other=l.exact(g);Basis c=b;trials++;
                                if(more.check(c,other,g)){
                                    Bits sol=c.solution(more.N);more.verify(f,0,sol);more.verify(other,g,sol);
                                    if(!example){printf("Example h=%d H=%u direction=%d solution words:",h,H,g);
                                        for(int i=0;i<more.W;i++)printf(" %016llx",sol[i]);puts("");example=true;}
                                    bin=1;break;
                                }
                            }
                        }
                    }
                }
                hist[bin]+=w;orb[bin]++;if(bin>=2&&!first)first=H;
                if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d old=%lld new=%lld open=%lld first_open=%u\n",h,hist[0],hist[1],hist[2]+hist[3],first);
                    return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(hist[0]+hist[1]+hist[2]+hist[3]==C(25,h));
        printf("h=%d endpoint baseline=%lld new=%lld zero-coset obstruction=%lld all directions missed=%lld; "
               "open orbits=%lld first_open=%u direction tests=%lld\n",
               h,hist[0],hist[1],hist[2],hist[3],orb[2]+orb[3],first,trials);
        for(int b:{34,35}){
            long long per=C(25-h,18-h)*C(18,b-2*h);
            printf(" b=%d certified %lld / %lld labeled (support,B)\n",b,per*(hist[0]+hist[1]),per*C(25,h));
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_direction_") as td:
    src, exe = Path(td, "direction.cpp"), Path(td, "direction")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

```python
import base64, shutil, struct, subprocess, tempfile, zlib
from pathlib import Path

# Recheck h=12,13 without the upgrade-tree pruning. For h=9 the entire
# residual has length 48. Split on its actual total T: if T is nonzero
# mod 4, its full layer cannot occur in the zero coset; if T=4a, the
# full layer has only target a, its length-44 zero-coset layer is empty,
# and the length-40 layer is bounded by the exact eight-term complement.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using F=array<U,14>;using B=array<U,10>;using V=array<int,5>;
const int A[5]={0,3,5,6,7};const K ALL=(1u<<25)-1;
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
int label(int k){return 64+8*A[k/5]+A[k%5];}
long long C(int n,int k){if(k<0||k>n)return 0;long long z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
U shift(U x,int a){
    static const U lo[]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
        0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(;a;a&=a-1){int i=ix(a),s=1<<i;x=((x&lo[i])<<s)|((x>>s)&lo[i]);}return x;
}
F packets(K H){F f={1};int h=0;for(;H;H-=bit(H)){int a=label(ix(H))&63;++h;
    for(int j=h;j;j--)f[j]|=shift(f[j-1],a);}return f;}
struct Local{
    struct Data{int lo=0,mid=0,hi=0,n=0;F sums={};};
    vector<Data> v;vector<int> by[128];int all;
    Local(K H):v(1u<<pc(H)),all(int(v.size())-1){
        int labels[14],n=0;for(K t=H;t;t-=bit(t))labels[n++]=label(ix(t));
        v[0].sums[0]=1;by[0].push_back(0);
        for(int s=1;s<=all;s++){
            auto&p=v[s&(s-1)];auto&x=v[s];int a=labels[ix(s)];
            x.lo=p.lo^a;x.mid=p.mid^(p.lo&a);x.hi=p.hi^(p.mid&p.lo&a);x.n=p.n+1;
            x.sums[0]=1;for(int j=1;j<=x.n;j++)x.sums[j]=p.sums[j]|shift(p.sums[j-1],a&63);
            by[x.lo].push_back(s);
        }
    }
    F exact(int g){
        F out={};for(int P:by[0]){auto&p=v[P];for(int V:by[p.mid^g]){
            auto&z=v[V];auto&rem=v[all^(P|V)];int l=p.n+2*z.n;assert(l%4==2*(g>>6));
            int a=(p.hi^z.mid^(p.mid&z.lo))&63;
            for(int w=0;w<=rem.n;w++)out[l/4+w]|=shift(rem.sums[w],a);
        }}return out;
    }
};
U low[11][64]; // even coordinate sums, grouped by the six middle bits
void initlow(){
    for(int n=0;n<=10;n+=2){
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
            if(ok)low[n][((x&7)<<3)|(y&7)]|=1ull<<((x&56)|(y>>3));
        }
    }
    assert(!low[4][0]&&low[0][0]==1&&__builtin_popcountll(low[8][0])==51);
    // If both axes have <=3 labels occurring twice, cover the frequent
    // labels by three per axis. The 3x3 square contributes at most 27,
    // the other two rows and two columns at most four further terms.
    // Thus N>=32 suffices for the two-term trimming lemma.
    auto val=[](int a){return (a&1)+2*(a&2)+4*(a&4);};
    auto plus=[](int x,int y){int s=0;for(int b:{0,2,4})s|=(((x>>b)+(y>>b))&3)<<b;return s;};
    U pairs=0;for(int a:A)for(int b:A)pairs|=1ull<<plus(val(a),val(b));
    for(int omit=0;omit<5;omit++)for(int t=0;t<64;t++){
        bool ok=false;
        for(int i=0;i<5;i++)for(int j=i;j<5;j++)if(i!=omit&&j!=omit){
            int p=plus(val(A[i]),val(A[j]));bool bad=false;
            for(U s=pairs;s;s&=s-1)if(plus(p,__builtin_ctzll(s))==t)bad=true;
            if(!bad)ok=true;
        }
        assert(ok);
    }
}
struct Basis{
    array<B,640> p={};int W;
    Basis(int w):W(w){}
    bool insert(B r){
        for(int w=W-1;w>=0;--w)while(r[w]){
            int k=w*64+63-__builtin_clzll(r[w]);if(!k)return false;
            if(!p[k][w]){p[k]=r;return true;}
            for(int i=0;i<=w;i++)r[i]^=p[k][i];
        }
        return true;
    }
    B sol(int N){
        B x={1};for(int k=1;k<N;k++){
            int t=0;for(int i=0;i<W;i++)t^=__builtin_parityll(x[i]&p[k][i]);if(t)x[k/64]|=1ull<<(k%64);
        }return x;
    }
};
struct Test{
    int n,d,N=0,W;bool relax;B ev[2][14][64]={};
    Test(int h,bool relax):n(84-4*h),d(15-h+int(relax)),relax(relax){
        assert(n>=32);
        for(int e=0;e<=int(relax);e++)for(int i=0;i<=d-e;i++)for(int m=0;m<64;m++)if(i+pc(m)<=d-e){
            assert(N<640);
            for(int side=e;side<2;side++)for(int j=0;j<14;j++)if((j&i)==i)
                for(int a=0;a<64;a++)if((a&m)==m)ev[side][j][a][N/64]|=1ull<<(N%64);
            N++;
        }W=(N+63)/64;
    }
    // cond=-3 unconditioned, -2 T nonzero modulo four, -1 T zero
    // modulo four with arbitrary high bits, 0..63 means T=4*cond.
    template<class Fn> bool visit(const F&f,int g,int cond,Fn use){
        int e=g>>6,v=g&63;
        for(int j=0;4*j+2*e<=n;j++){
            int len=4*j+2*e;if(!len)continue;
            if(!relax&&len>=n-4)break;
            U possible=len<=10?low[len][v]:~0ull;
            int k=n-len;
            if(cond==-2&&!k&&!v)possible=0;
            if(cond>=-1&&k<=10){
                U comp=low[k][v];
                // T=4a; complement of 2v+4y has middle v and
                // high a^y^v. At unknown a only emptiness is usable.
                if(cond>=0)possible&=shift(comp,cond^v);
                else if(!comp)possible=0;
            }
            int w=12-j-e;U good=w>=0?shift(f[w],v):0;
            for(U bad=possible&~good;bad;bad&=bad-1)
                if(!use(ev[!!g][j][__builtin_ctzll(bad)]))return false;
        }
        return true;
    }
    bool impose(Basis&b,const F&f,int g,int cond){
        return visit(f,g,cond,[&](const B&r){return b.insert(r);});
    }
    void verify(const F&f,int g,int cond,const B&sol){
        assert(sol[0]&1);
        assert(visit(f,g,cond,[&](const B&r){
            int p=0;for(int w=0;w<W;w++)p^=__builtin_parityll(r[w]&sol[w]);return !p;
        }));
    }
    bool baseline(const F&f){
        if(f[12]&1)return true;Basis b(W);if(!impose(b,f,0,-3))return false;
        verify(f,0,-3,b.sol(N));return true;
    }
};
vector<int> dirs;
struct Repair{
    Test&T;Local&l;F f[128];bool ready[128]={};
    Repair(Test&T,Local&l,const F&base):T(T),l(l){f[0]=base;ready[0]=true;}
    bool check(int cond){
        Basis b(T.W);if(!T.impose(b,f[0],0,cond))return false;
        for(int g:dirs){
            if(!ready[g]){f[g]=l.exact(g);ready[g]=true;}
            Basis c=b;if(!T.impose(c,f[g],g,cond))continue;
            B sol=c.sol(T.N);T.verify(f[0],0,cond,sol);T.verify(f[g],g,cond,sol);return true;
        }
        return false;
    }
};
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);initlow();
    vector<array<int,25>> perm;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        array<int,25>p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];perm.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    for(int w=1;w<=7;w++)for(int g=1;g<128;g++)if(pc(g)==w)dirs.push_back(g);
    auto start=chrono::steady_clock::now();
    for(int h:{9,13,12}){
        Test old(h,false),more(h,true);vector<bool>seen(1u<<25);long long hist[5]={},orbits=0;
        vector<K> misses;
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perm){K z=0;for(K s=H;s;s-=bit(s))z|=1u<<p[ix(s)];
                    if(!seen[z]){seen[z]=true;w++;}}
                int bin=0;
                if(!old.baseline(packets(H))){
                    Local l(H);F f=l.exact(0);
                    if(!old.baseline(f)){
                        Repair r(more,l,f);
                        if(r.check(-3))bin=1;
                        else if(!r.check(-2))bin=4;
                        else if(r.check(-1))bin=2;
                        else{
                            bin=3;for(int t=0;t<64;t++){
                                if(h==9&&!t)continue; // take the whole residual
                                if(!r.check(t)){bin=4;break;}
                            }
                        }
                    }
                }
                hist[bin]+=w;if(bin==4)misses.push_back(H);orbits++;
                if((orbits&63)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                    printf("PARTIAL h=%d orbits=%lld open labeled H=%lld\n",h,orbits,hist[4]);return 0;
                }
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(hist[0]+hist[1]+hist[2]+hist[3]+hist[4]==C(25,h));
        printf("h=%d H-orbits=%lld endpoint=%lld direction=%lld coarse-total=%lld exact-high-bits=%lld open=%lld open-orbits=%zu\n",
               h,orbits,hist[0],hist[1],hist[2],hist[3],hist[4],misses.size());
        for(int b:{34,35}){
            long long per=C(25-h,18-h)*C(18,b-2*h);
            printf(" b=%d certified %lld / %lld labeled (support,B)\n",b,per*(C(25,h)-hist[4]),per*C(25,h));
        }
        if(!misses.empty()){printf("MASKS %d",h);for(K x:misses)printf(" %u",x);puts("");}
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_total_") as td:
    src, exe = Path(td, "total.cpp"), Path(td, "total")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    p = subprocess.Popen([str(exe)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        if not line.startswith("MASKS "):
            print(line.rstrip(), flush=True)
            continue
        _, h, *items = line.split()
        masks = list(map(int, items))
        diffs = [b-a for a,b in zip([0]+masks, masks)]
        raw = struct.pack("<%dI" % len(diffs), *diffs)
        print(f"h={h} open orbit reps, zlib/base85 little-endian uint32 deltas:",
              base64.b85encode(zlib.compress(raw, 9)).decode(), flush=True)
    assert p.wait() == 0
```

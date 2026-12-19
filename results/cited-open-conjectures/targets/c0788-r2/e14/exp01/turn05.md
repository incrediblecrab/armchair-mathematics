```python
from pathlib import Path
import tempfile, subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=int64_t; using M=unsigned; using W=uint64_t;
constexpr M ALL=(1u<<18)-1;
constexpr int U[]={1,5,7,11,13,17};
inline M rot(M a,int t){return ((a<<t)&ALL)|(a>>(18-t));}
int weight(int t){return 108*(t==0)-36*(t%9==0)-24*(t%6==0)+8*(t%3==0)-3*(t%2==0)+1;}
I ch[38][38];int cap,Y[9],c[18],sid;
M tail[10][29];vector<array<int,18>> stab;
struct DP{I f[20][18];};
void add(DP& a,int y,int n){
    for(int j=min(19,n);j;--j){
        for(int t=0;t<18-y;++t)a.f[j][t]+=a.f[j-1][t+y];
        for(int t=18-y;t<18;++t)a.f[j][t]+=a.f[j-1][t+y-18];
    }
}
M bound_(const DP& d,int q,M p){
    int n=37-q;const I zero[18]={};const I *a[15],*b[15];I mul[15],s=0;
    for(int k=0;k<=q/2;++k){
        int j=18-k;a[k]=j<=n?d.f[j]:zero;b[k]=j+1<=n?d.f[j+1]:zero;
        mul[k]=ch[q][k]*(2*k==q?1:2);
        s+=mul[k]*(*min_element(a[k],a[k]+18)+*min_element(b[k],b[k]+18));
    }
    if(s>0)return 0;
    if(__builtin_popcount(p)>6)return p;
    M keep=0;
    for(M pp=p;pp;pp&=pp-1){
        int v=__builtin_ctz(pp);I l=0;
        for(int k=0;k<=q/2;++k){
            I m=INT64_MAX;
            for(int t=0;t<v;++t)m=min(m,a[k][t]+b[k][t+18-v]);
            for(int t=v;t<18;++t)m=min(m,a[k][t]+b[k][t-v]);
            l+=mul[k]*m;
        }
        if(l<=0)keep|=1u<<v;
    }
    return keep;
}

// If d is the stabilizer index, EVERY local image in C_d is aperiodic.
// Minimize widths only over local images consistent with that condition.
int width_[8][8][3],ds[]={6,9,18};
W Z[2187][3][35];
void init(){
    for(auto &a:width_)for(auto& b:a)fill(b,b+3,40);
    for(M m=1;m<=ALL;++m){
        int L=__builtin_popcount(m);if(L>7)continue;
        M sums[8]={1};int top=0;
        for(M p=m;p;p&=p-1){
            int x=__builtin_ctz(p);++top;
            for(int k=top;k;--k)sums[k]|=rot(sums[k-1],x);
        }
        for(int k=0;k<=L;++k)for(int j=0;j<3;++j){
            int d=ds[j];M z=sums[k],full=(1u<<d)-1;
            for(int t=d;t<18;t+=d)z|=sums[k]>>t;
            z&=full;
            bool per=false;
            for(int p:{2,3})if(d%p==0){
                int b=d/p;
                if((((z<<b)&full)|(z>>(d-b)))==z)per=true;
            }
            if(!per)width_[L][k][j]=min(width_[L][k][j],__builtin_popcount(z)-1);
        }
    }
    for(int a=0;a<2187;++a)for(int b=0;b<2187;++b){
        int s=0;for(int u=a,v=b;u&&v;u/=3,v/=3)s+=(u%3)*(v%3);
        Z[a][s%3][b/64]|=W(1)<<(b%64);
    }
    for(int L=2;L<=7;++L){
        printf("aperiodic C6 minimum widths L=%d:",L);
        for(int k=1;k<L;++k)printf(" %d",width_[L][k][0]);puts("");
    }
}
int yl[9],C[9],K[9],low_[9],high_[9],ls[10],hs[10],power_[9],cutoff;
int w[9][8][3],suffix[10][3];
struct Occ{uint16_t code,par;unsigned char k[9];};
vector<Occ> occ;
void os(int i,int left,int h,int a,int b,int e,int code,int par){
    if(left<ls[i]||left>hs[i]||a+suffix[i][0]<5||b+suffix[i][1]<8||e+suffix[i][2]<17)return;
    if(i==9){
        if(h%18)return;
        Occ o;o.code=code;o.par=par;
        for(int j=0;j<9;++j)o.k[j]=K[j];occ.push_back(o);return;
    }
    int lo=max(low_[i],left-hs[i+1]),hi=min(high_[i],left-ls[i+1]);
    for(int k=lo;k<=hi;++k){
        K[i]=k;int *v=w[i][k];
        os(i+1,left-k,h+k*yl[i],a+v[0],b+v[1],e+v[2],code+(k%3)*power_[i],par|((k&1)<<i));
    }
}
struct Split{int i,b;};
bool parityok(){
    // A bad pure-parity labeling solves <k,p>=1 simultaneously for every k.
    int basis[9]={};
    for(auto&o:occ){
        int v=2*o.par+1;
        while(v>1){
            int j=30-__builtin_clz(unsigned(v));
            if(!basis[j]){basis[j]=v;break;}v^=basis[j];
        }
        if(v==1)return true;
    }
    return false;
}
bool test3(int ex,int b){
    W need[35];fill(need,need+35,~W(0));need[34]=(W(1)<<11)-1;
    int live[35],n=35;for(int j=0;j<n;++j)live[j]=j;
    for(auto&o:occ){
        int lo=ex<0?0:max(0,int(o.k[ex])-C[ex]+b);
        int hi=ex<0?0:min(b,int(o.k[ex]));
        if(hi-lo>=2)return true;
        const W *z=Z[o.code][(3-lo%3)%3];
        const W *z2=Z[o.code][(3-hi%3)%3];
        for(int i=0;i<n;){
            int j=live[i];need[j]&=~(z[j]|z2[j]);
            if(!need[j])live[i]=live[--n];else ++i;
        }
        if(!n)return true;
    }
    return false;
}
I stat_[4],neg_,eq_;int examples;
void analyze(I s){
    int n=0;for(int y=0;y<18;++y)if(c[y]){yl[n]=y;C[n++]=c[y];}
    int t=1;while(t<9&&(yl[t]-yl[0])%3==0)++t;if(t==9)abort();
    int p=1;for(int i=0;i<9;++i){power_[i]=0;if(i!=0&&i!=t){power_[i]=p;p*=3;}}
    bool parity=false,mod3=false;int stage=1;
    for(int cut:{4,3,2}){
        cutoff=cut;int heavy=0;
        for(int i=0;i<9;++i){
            bool core=C[i]>=cut;heavy+=(core&&C[i]>=4);
            low_[i]=core?1:0;high_[i]=core?C[i]-1:1;
            for(int k=low_[i];k<=high_[i];++k)for(int j=0;j<3;++j)
                w[i][k][j]=core?width_[C[i]][k][j]:0;
        }
        if(heavy<2)abort();
        for(int i=8;i>=0;--i){
            hs[i]=hs[i+1]+high_[i];ls[i]=ls[i+1]+low_[i];
            for(int j=0;j<3;++j){
                int mx=0;for(int k=low_[i];k<=high_[i];++k)mx=max(mx,w[i][k][j]);
                suffix[i][j]=suffix[i+1][j]+mx;
            }
        }
        occ.clear();os(0,18,0,0,0,0,0,0);if(occ.empty())continue;
        stage=2;
        // Parity/mixed and mod-3 classes are defined by the current core,
        // so do NOT combine successful half-tests from different cutoffs.
        parity=parityok();
        int n7=count(C,C+9,7);
        mod3=true;
        if(n7<2){
            if(!n7)mod3=test3(-1,0);
            for(int i=0;i<9&&mod3;++i)if(C[i]>=cut&&(!n7||C[i]==7))
                for(int b=max(1,C[i]-6);b<=C[i]/2&&mod3;++b)mod3=test3(i,b);
        }
        // If a core row is mixed parity, index 2 is impossible for all
        // admitted occupancies. Index 3 needs at most one mixed-mod3 core
        // row, with two labels. If all core rows are parity-pure, at least
        // two heavy rows must be mixed mod3, hence index 3 is impossible.
        if(parity&&mod3){++stat_[0];return;}
        stage=parity?3:2;
    }
    ++stat_[stage];
    if(examples++<18){
        printf("unresolved cap=%d stage=%d support=%d score=%lld c=",cap,stage,sid,(long long)s);
        for(int v:c)printf("%d",v);puts("");
    }
}
void record(I s){
    if(s>0||*max_element(c,c+18)!=cap)return;
    for(auto&p:stab)for(int i=0;i<18;++i){if(c[p[i]]<c[i])return;if(c[p[i]]>c[i])break;}
    if(s<0)++neg_;else ++eq_;analyze(s);
}
void dfs(const DP& d,int i,int q,int sum,M p){
    p&=rot(tail[i][q],sum);if(!p)return;
    if(i==7){
        int y=Y[7],z=Y[8];
        for(int a=max(0,q-cap+1);a<=min(q,cap-1);++a){
            int b=q-a;if(!(p>>((sum+a*y+b*z)%18)&1))continue;
            I s=0;for(int j=0;j<=a;++j)for(int k=0;k<=b;++k)
                s+=ch[a][j]*ch[b][k]*d.f[18-j-k][(j*y+k*z)%18];
            c[y]=1+a;c[z]=1+b;record(s);
        }
        c[y]=c[z]=1;return;
    }
    if(i>=2&&q<=21&&!(p=bound_(d,q,p)))return;
    int y=Y[i];DP work=d;
    for(int a=0;a<=min(cap-1,q);++a){
        if(q-a<=(8-i)*(cap-1)){c[y]=1+a;dfs(work,i+1,q-a,(sum+a*y)%18,p);}
        if(a<min(cap-1,q))add(work,y,38-q+a);
    }
    c[y]=1;
}
void run(int mask){
    stab.clear();fill(c,c+18,0);
    for(int u:U)for(int t=0;t<18;++t){
        int m=0;array<int,18> p;
        for(int i=0;i<18;++i){p[i]=(u*i+t)%18;if(mask>>i&1)m|=1<<p[i];}
        if(m==mask)stab.push_back(p);
    }
    DP d={};for(int t=0;t<18;++t)d.f[0][t]=weight(t);
    int n=0,s=0;
    for(int i=0;i<18;++i){int y=7*i%18;if(mask>>y&1){Y[n++]=y;c[y]=1;add(d,y,n);s+=y;}}
    for(auto &a:tail)fill(a,a+29,0);tail[9][0]=1;
    for(int i=8;i>=0;--i)for(int q=0;q<=28;++q)for(int a=0;a<cap&&a<=q;++a)
        tail[i][q]|=rot(tail[i+1][q-a],a*Y[i]%18);
    dfs(d,0,28,s%18,ALL);
}
int main(){
    init();ch[0][0]=1;for(int n=1;n<=37;++n){ch[n][0]=1;for(int k=1;k<=n;++k)ch[n][k]=ch[n-1][k-1]+ch[n-1][k];}
    vector<char>seen(1<<18);vector<int> reps;
    for(int m=0;m<1<<18;++m)if(!seen[m]&&__builtin_popcount(unsigned(m))==9){
        reps.push_back(m);for(int u:U){M v=0;for(int i=0;i<18;++i)if(m>>i&1)v|=1u<<(u*i%18);
            for(int t=0;t<18;++t)seen[rot(v,t)]=1;}
    }
    auto start=chrono::steady_clock::now();
    for(cap=5;cap<=7;++cap){
        fill(stat_,stat_+4,0);neg_=eq_=examples=0;
        for(sid=0;sid<471;++sid){
            run(reps[sid]);
            double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
            if(sec>252){++sid;break;}
        }
        printf("cap=%d supports=%d/471 negative=%lld equality=%lld excluded=%lld no_occupancy=%lld parity_unresolved=%lld mod3_unresolved=%lld cumulative_s=%.2f\n",cap,sid,(long long)neg_,(long long)eq_,(long long)stat_[0],(long long)stat_[1],(long long)stat_[2],(long long)stat_[3],chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
        if(sid<471)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"a.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17",str(p/"a.cpp"),"-o",str(p/"a")],check=True)
    subprocess.run([str(p/"a")],check=True,timeout=275)
```

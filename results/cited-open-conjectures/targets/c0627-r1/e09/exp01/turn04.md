```python
import shutil, subprocess, tempfile
from pathlib import Path

# Self-contained: no files from earlier runs are needed.
# H={B>=2}, Q={B odd}. On H the baseline half-cap is 5; an upgrade
# in Q changes 5->7 on H or 0->3 outside. Add the B=0 lights only if
# the positive core does not already certify every allowed decrement.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using K=unsigned;
using V=array<int,5>;
using M=array<int,25>;
const K ALL=(1u<<25)-1;
int pc(K z){return __builtin_popcount(z);}
int ix(K z){return __builtin_ctz(z);}
K bit(K z){return z&-z;}
long long C(int n,int k){
    if(k<0||k>n)return 0;
    long long a=1;for(int i=1;i<=k;i++)a=a*(n-i+1)/i;return a;
}
struct Mar{V a;array<int,32>s;};
struct Solver{
    int q,n;
    vector<Mar> ms;
    vector<array<unsigned long long,16>> tab[5];
    Solver(int mod):q(mod),n(6*mod){
        for(int t=0;t<q;t++)gen({(q-t)%q,t,t,t,(2*q-2*t)%q},0,n);
        stable_sort(ms.begin(),ms.end(),[&](const Mar&a,const Mar&b){
            auto cost=[&](const V&v){int z=0;for(int x:v)z+=(5*x-n)*(5*x-n);return z;};
            return cost(a.a)<cost(b.a);
        });
        if(q==8){
            assert(ms.size()==595);
            for(int i=0;i<5;i++){
                tab[i].resize(n+1);
                for(unsigned j=0;j<ms.size();j++)
                    for(int t=ms[j].a[i];t<=n;t++)tab[i][t][j/64]|=1ull<<(j%64);
            }
        }
    }
    void gen(V a,int i,int left){
        if(i==5){
            if(!left){Mar m={a,{}};for(K s=1;s<32;s++)m.s[s]=m.s[s-bit(s)]+a[ix(s)];
                ms.push_back(m);}
            return;
        }
        for(int j=a[i];j<=left;j+=q){V v=a;v[i]=j;gen(v,i+1,left-j);}
    }
    int eligible(V a,int*out){
        int sz=0;for(int&x:a)x=min(n,x);
        if(q==8){
            for(unsigned w=0;64*w<ms.size();w++){
                auto z=tab[0][a[0]][w];for(int i=1;i<5;i++)z&=tab[i][a[i]][w];
                for(;z;z&=z-1)out[sz++]=64*w+__builtin_ctzll(z);
            }
        }else for(unsigned j=0;j<ms.size();j++){
            bool ok=true;for(int i=0;i<5;i++)ok&=ms[j].a[i]<=a[i];if(ok)out[sz++]=j;
        }
        return sz;
    }
    void extract(const M&u,const V&r,const V&c,M&y){
        int a[12][12]={};
        for(int i=0;i<5;i++){a[10][i]=r[i];a[i+5][11]=c[i];
            for(int j=0;j<5;j++)a[i][5+j]=u[5*i+j];}
        for(int sent=0;sent<n;){
            int p[12],que[12]={10},end=1;fill(p,p+12,-1);p[10]=10;
            for(int i=0;i<end&&p[11]<0;i++)for(int j=0;j<12;j++)
                if(p[j]<0&&a[que[i]][j]){p[j]=que[i];que[end++]=j;}
            assert(p[11]>=0);int w=n-sent;
            for(int j=11;j!=10;j=p[j])w=min(w,a[p[j]][j]);
            for(int j=11;j!=10;j=p[j]){a[p[j]][j]-=w;a[j][p[j]]+=w;}sent+=w;
        }
        int A[5]={0,3,5,6,7},s[6]={};
        for(int k=0;k<25;k++){
            y[k]=a[5+k%5][k/5];assert(y[k]>=0&&y[k]<=u[k]);
            for(int j=0;j<3;j++){s[j]+=y[k]*((A[k/5]>>j)&1);s[j+3]+=y[k]*((A[k%5]>>j)&1);}
        }
        assert(accumulate(y.begin(),y.end(),0)==n);for(int x:s)assert(x%q==0);
    }
    bool find(const M&u,M*y=nullptr){
        V r={},c={};for(int k=0;k<25;k++){r[k/5]+=u[k];c[k%5]+=u[k];}
        assert(ms.size()<4096);int R[4096],S[4096],nr=eligible(r,R),nc=eligible(c,S);
        if(!nr||!nc)return false;
        int sub[32][5]={};
        for(K s=1;s<31;s++)for(int j=0;j<5;j++)sub[s][j]=sub[s-bit(s)][j]+u[5*ix(s)+j];
        for(int j=0;j<nc;j++){
            const V&col=ms[S[j]].a;int lim[32]={};
            for(int s=1;s<31;s++)for(int k=0;k<5;k++)lim[s]+=min(sub[s][k],col[k]);
            for(int i=0;i<nr;i++){
                auto&m=ms[R[i]];int s=1;while(s<31&&m.s[s]<=lim[s])++s;
                if(s==31){if(y)extract(u,m.a,col,*y);return true;}
            }
        }
        return false;
    }
};
Solver half(8),full(16);
chrono::steady_clock::time_point start;
long long calls,cores,completed,visited[19],openN[19],lightN[2],allN[2];
int h; K failD;
void clockcheck(){
    if((++calls&16383)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
        printf("Time limit in h=%d: %lld H-orbits fully processed; no full-layer claim for this h.\n",h,completed);
        fflush(stdout);exit(0);
    }
}
bool branch(const M&u,K d,int left,unordered_set<K>&seen){
    if(!seen.insert(d).second)return true;
    M v=u,y;for(K t=d;t;t-=bit(t))--v[ix(t)];
    clockcheck();
    if(!half.find(v,left?&y:nullptr)){failD=d;return false;}
    if(left)for(int k=0;k<25;k++)if(!(d>>k&1)&&u[k]&&y[k]==u[k])
        if(!branch(u,d|(1u<<k),left-1,seen))return false;
    return true;
}
bool robust(const M&u,int budget){
    clockcheck();M v=u;for(int&x:v)if(x)--x;
    if(half.find(v))return true;
    unordered_set<K>seen;return branch(u,0,budget,seen);
}
void finish(M&u,K used,K avail,int left,int b,int w){
    if(left){
        for(;pc(avail)>=left;avail-=bit(avail)){
            K z=bit(avail);u[ix(z)]=1;finish(u,used|z,avail-z,left-1,b,w);u[ix(z)]=0;
        }
        return;
    }
    lightN[b-34]+=w;int d=2*b-66;
    if(robust(u,d))return;
    K D=failD;while(pc(D)<d)D|=bit(used&~D);
    M m={},x;
    for(int k=0;k<25;k++)if(used>>k&1)m[k]=2*(u[k]-int(D>>k&1))+1;
    assert(accumulate(m.begin(),m.end(),0)==186);
    bool yes=full.find(m,&x);
    printf("EVEN HYPOTHESIS FAILS b=%d D=%u M(row-major)=",b,D);
    for(int a:m)printf(" %d",a);
    if(yes){printf("\nUnrestricted 96-profile:");for(int a:x)printf(" %d",a);}
    else{
        // Independently certify every margin pair, including unbounded ones.
        long long pairs=0;int mingap=1000;
        for(auto&r:full.ms)for(auto&c:full.ms){
            int gap=0;
            for(K s=1;s<32;s++){
                int rhs=0;
                for(int j=0;j<5;j++){
                    int t=0;for(K z=s;z;z-=bit(z))t+=m[5*ix(z)+j];
                    rhs+=min(t,c.a[j]);
                }
                gap=max(gap,r.s[s]-rhs);
            }
            assert(gap>0);mingap=min(mingap,gap);++pairs;
        }
        printf("\nN96=0; violated Hall cuts for %lld pairs, minimum positive gap=%d",pairs,mingap);
    }
    puts("");fflush(stdout);exit(0);
}
void process(K H,int w){
    M base={};for(K t=H;t;t-=bit(t))base[ix(t)]=5;
    visited[0]++;
    if(robust(base,4))return;
    unordered_set<K>open={0};
    for(int l=0;!open.empty();l++){
        openN[l]+=open.size();
        unordered_set<K> next;
        for(K q:open){
            M u=base;for(K t=q;t;t-=bit(t)){int k=ix(t);u[k]=u[k]?7:3;}
            int b=2*h+l;K used=H|q;
            if(b==35||(b==34&&!robust(u,2)))
                finish(u,used,ALL^used,18-pc(used),b,w);
            if(b==35)continue;
            K add=ALL^q;if(pc(used)==18)add&=H;if(q)add&=bit(q)-1;
            for(;add;add-=bit(add)){
                K z=bit(add),qq=q|z;bool ok=true;
                for(K t=q;t;t-=bit(t))if(!open.count(qq^bit(t))){ok=false;break;}
                if(!ok)continue;
                M v=u;int k=ix(z);v[k]=v[k]?7:3;
                visited[l+1]++;if(!robust(v,4))next.insert(qq);
            }
        }
        open.swap(next);
    }
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);start=chrono::steady_clock::now();
    vector<M> perms;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        M p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
        perms.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    assert(perms.size()==72);
    for(h=17;h>=8;--h){
        completed=calls=0;long long labeled=0;
        fill(visited,visited+19,0);fill(openN,openN+19,0);fill(lightN,lightN+2,0);
        vector<bool> seen(1u<<25);
        for(K H=(1u<<h)-1;H<=ALL;){
            if(!seen[H]){
                int w=0;for(auto&p:perms){
                    K z=0;for(K t=H;t;t-=bit(t))z|=1u<<p[ix(t)];
                    if(!seen[z]){seen[z]=true;w++;}
                }
                process(H,w);completed++;labeled+=w;
            }
            K a=bit(H),b=H+a;H=b|(((H^b)/a)>>2);
        }
        assert(labeled==C(25,h));
        printf("CLOSED h=%d H-orbits=%lld labeled H=%lld\n",h,completed,labeled);
        for(int l=0;l<=18;l++)if(visited[l])
            printf(" Q-size %d: tested %lld, core still open at budget 4: %lld\n",l,visited[l],openN[l]);
        for(int b:{34,35})printf(" b=%d labeled (support,B) certified=%lld; needed explicit light completions=%lld\n",
            b,C(25,18)*C(18,h)*C(18,b-2*h),lightN[b-34]);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_layers_") as td:
    src = Path(td, "layers.cpp")
    exe = Path(td, "layers")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

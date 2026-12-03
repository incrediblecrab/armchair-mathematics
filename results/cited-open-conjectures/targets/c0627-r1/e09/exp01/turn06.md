```python
import shutil, subprocess, tempfile
from pathlib import Path

# h=8 at b=34 is exactly eight B=3 cells and ten B=1 cells.
# First use margins divisible by 8 on both sides: this permits the full
# S5 x S5 and transposition. A successful robust light subset certifies
# all its supersets. On misses, restore the actual row/column labels.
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
using K=unsigned;
using V=array<int,5>;
using M=array<int,25>;
int ix(K x){return __builtin_ctz(x);}
int pc(K x){return __builtin_popcount(x);}
K bit(K x){return x&-x;}
K nextset(K x){K a=bit(x),b=x+a;return b|(((x^b)/a)>>2);}
const K ALL=(1u<<25)-1;
struct Mar{V a;array<int,32>s;};
struct Solver{
    int q,n;
    vector<Mar> ms;
    vector<vector<unsigned long long>> tab[5];
    Solver(int mod,int mode):q(mod),n(6*mod){
        for(int t=0;t<q;t++)if(mode==2||!t||(mode==1&&t==q/2))
            gen({(q-t)%q,t,t,t,(2*q-2*t)%q},0,n);
        stable_sort(ms.begin(),ms.end(),[&](const Mar&a,const Mar&b){
            auto cost=[&](const V&m){int z=0;for(int x:m)z+=(5*x-n)*(5*x-n);return z;};
            return cost(a.a)<cost(b.a);
        });
        for(int i=0;i<5;i++){
            tab[i].assign(n+1,vector<unsigned long long>((ms.size()+63)/64));
            for(unsigned k=0;k<ms.size();k++)for(int x=ms[k].a[i];x<=n;x++)
                tab[i][x][k/64]|=1ull<<(k%64);
        }
    }
    void gen(V a,int i,int left){
        if(i==5){
            if(!left){Mar m={a,{}};for(K s=1;s<32;s++)m.s[s]=m.s[s-bit(s)]+a[ix(s)];
                ms.push_back(m);}
            return;
        }
        for(int x=a[i];x<=left;x+=q){V v=a;v[i]=x;gen(v,i+1,left-x);}
    }
    int eligible(V a,int*out){
        int count=0;for(int&x:a)x=min(n,x);
        for(unsigned w=0;w<tab[0][0].size();w++){
            auto z=tab[0][a[0]][w];for(int i=1;i<5;i++)z&=tab[i][a[i]][w];
            for(;z;z&=z-1)out[count++]=64*w+__builtin_ctzll(z);
        }
        return count;
    }
    bool find(const M&u, V&r,V&c){
        V a={},b={};for(int k=0;k<25;k++){a[k/5]+=u[k];b[k%5]+=u[k];}
        int R[2048],C[2048];assert(ms.size()<=2048);
        int nr=eligible(a,R);if(!nr)return false;
        int nc=eligible(b,C);if(!nc)return false;
        int s[32][5]={};
        for(K i=1;i<31;i++)for(int j=0;j<5;j++)s[i][j]=s[i-bit(i)][j]+u[5*ix(i)+j];
        for(int j=0;j<nc;j++){
            const V&v=ms[C[j]].a;int lim[32]={};
            for(int i=1;i<31;i++)for(int k=0;k<5;k++)lim[i]+=min(s[i][k],v[k]);
            for(int i=0;i<nr;i++){
                const auto&m=ms[R[i]];int t=1;while(t<31&&m.s[t]<=lim[t])++t;
                if(t==31){r=m.a;c=v;return true;}
            }
        }
        return false;
    }
    K flow(const M&u,const V&r,const V&c,M&y){
        int a[12][12]={};
        for(int i=0;i<5;i++){
            a[10][i]=r[i];a[i+5][11]=c[i];
            for(int j=0;j<5;j++)a[i][5+j]=u[5*i+j];
        }
        for(int sent=0;sent<n;){
            int p[12],que[12]={10},end=1;fill(p,p+12,-1);p[10]=10;
            for(int i=0;i<end&&p[11]<0;i++)for(int j=0;j<12;j++)
                if(p[j]<0&&a[que[i]][j]){p[j]=que[i];que[end++]=j;}
            assert(p[11]>=0);int w=n-sent;
            for(int j=11;j!=10;j=p[j])w=min(w,a[p[j]][j]);
            for(int j=11;j!=10;j=p[j]){a[p[j]][j]-=w;a[j][p[j]]+=w;}sent+=w;
        }
        K sat=0;int A[5]={0,3,5,6,7},count=0,s[6]={};
        for(int k=0;k<25;k++){
            int z=y[k]=a[5+k%5][k/5];assert(z>=0&&z<=u[k]);count+=z;
            if(z&&z==u[k])sat|=1u<<k;
            for(int j=0;j<3;j++){s[j]+=z*((A[k/5]>>j)&1);s[j+3]+=z*((A[k%5]>>j)&1);}
        }
        assert(count==n);for(int x:s)assert(x%q==0);return sat;
    }
};
Solver zero(8,0),four(8,1),eight(8,2),sixteen(16,2);
K failD;
bool branch(Solver&s,M&u,K D,int left,unordered_set<K>&done){
    if(!done.insert(D).second)return true;
    V r,c;if(!s.find(u,r,c)){failD=D;return false;}
    if(!left)return true;
    M y;K sat=s.flow(u,r,c,y)&~D;
    for(;sat;sat-=bit(sat)){
        int k=ix(sat);--u[k];bool ok=branch(s,u,D|bit(sat),left-1,done);++u[k];
        if(!ok)return false;
    }
    return true;
}
bool robust(Solver&s,M u){
    M low=u;for(int&x:low)if(x)--x;V r,c;
    if(s.find(low,r,c))return true;
    unordered_set<K>done;return branch(s,u,0,2,done);
}
M caps(K H,K L){
    M u={};for(K t=H;t;t-=bit(t))u[ix(t)]=7;for(K t=L;t;t-=bit(t))u[ix(t)]=3;
    return u;
}
struct Rep{K H;int w;vector<K> unresolved;};
vector<Rep> reps;
long long robustTests,zeroMiss;
chrono::steady_clock::time_point start;
double seconds(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void pass0(Rep&rep){
    K H=rep.H;vector<K> L(1<<17);
    K outside=ALL^H,bits[17];
    for(int k=0;k<17;k++){bits[k]=bit(outside);outside-=bits[k];}
    for(K x=1;x<L.size();x++)L[x]=L[x-bit(x)]|bits[ix(x)];
    vector<signed char> state(1<<17,0);
    auto test=[&](K x){
        if(!state[x]){robustTests++;state[x]=robust(zero,caps(H,L[x]))?1:-1;}
        return state[x]>0;
    };
    for(K x=(1<<10)-1;x<(1<<17);x=nextset(x)){
        if(state[x]==2)continue;
        if(!test(x)){rep.unresolved.push_back(L[x]);continue;}
        K m=x;
        for(K t=x;t;t-=bit(t))if(test(m^bit(t)))m^=bit(t);
        K rest=((1u<<17)-1)^m;
        for(K t=rest;;t=(t-1)&rest){state[m|t]=2;if(!t)break;}
    }
    zeroMiss+=(long long)rep.w*rep.unresolved.size();
}
void failure(M u){
    K D=failD;for(int k=0;pc(D)<2;k++)if(u[k])D|=1u<<k;
    M m={},x;int count=0;for(int k=0;k<25;k++)if(u[k])count+=(m[k]=2*(u[k]-int(D>>k&1))+1);
    assert(count==186);
    printf("No even witness: M* row-major:");for(int a:m)printf(" %d",a);puts("");
    V r,c;if(sixteen.find(m,r,c)){
        sixteen.flow(m,r,c,x);printf("Unrestricted 96-profile:");for(int a:x)printf(" %d",a);puts("");
    }else{
        long long pairs=0;int minGap=100;
        for(auto&R:sixteen.ms)for(auto&C:sixteen.ms){
            int gap=0;for(K I=1;I<32;I++){
                int rhs=0;for(int j=0;j<5;j++){
                    int z=0;for(K t=I;t;t-=bit(t))z+=m[5*ix(t)+j];rhs+=min(z,C.a[j]);
                }
                gap=max(gap,R.s[I]-rhs);
            }
            assert(gap>0);minGap=min(minGap,gap);++pairs;
        }
        printf("N96=0; %lld margin pairs with positive cut gap, minimum gap %d\n",pairs,minGap);
    }
    exit(0);
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);start=chrono::steady_clock::now();
    vector<M> perms;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        M p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];perms.push_back(p);
    }}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
    vector<bool> seen(1u<<25);long long totalH=0;
    for(K H=255;H<=ALL;H=nextset(H))if(!seen[H]){
        int w=0;for(auto&p:perms){K z=0;for(K t=H;t;t-=bit(t))z|=1u<<p[ix(t)];
            if(!seen[z]){seen[z]=true;w++;}}
        reps.push_back({H,w,{}});totalH+=w;
    }
    assert(totalH==1081575);
    long long processed=0;
    for(auto&rep:reps){
        pass0(rep);processed+=(long long)rep.w*19448;
        if(seconds()>248){
            printf("Partial divisible-margin census: %lld labeled placements; %lld closed, %lld unresolved.\n",
                   processed,processed-zeroMiss,zeroMiss);return 0;
        }
    }
    assert(processed==21034470600ll);
    printf("Divisible-margin census: %zu H-orbits, %lld robust tests, %lld/%lld labeled placements closed; %lld misses.\n",
           reps.size(),robustTests,processed-zeroMiss,processed,zeroMiss);
    // For a fixed graph, the roles of the special 000 and 111 labels on
    // either axis are 20 ordered choices. t=4 only cares about the 111 role.
    long long cases=0,closed=0;
    for(auto&rep:reps)for(K L:rep.unresolved){
        M u=caps(rep.H,L);
        for(int r4=0;r4<5;r4++)for(int c4=0;c4<5;c4++){
            auto order=[](int f,int z){
                V v={z,0,0,0,f};int n=1;
                for(int i=0;i<5;i++)if(i!=f&&i!=z)v[n++]=i;return v;
            };
            auto permute=[&](int r0,int c0){
                V r=order(r4,r0),c=order(c4,c0);M v;
                for(int k=0;k<25;k++)v[k]=u[5*r[k/5]+c[k%5]];return v;
            };
            if(!robust(four,permute(!r4,!c4))){
                for(int i=0;i<5;i++)if(i!=r4)for(int j=0;j<5;j++)if(j!=c4){
                    M v=permute(i,j);if(!robust(eight,v))failure(v);
                }
            }
        }
        closed+=(long long)rep.w;++cases;
        if((cases&15)==0&&seconds()>260){
            printf("Relabeled %lld more labeled placements (all 400 role pairs); remaining %lld.\n",
                   closed,zeroMiss-closed);return 0;
        }
    }
    assert(closed==zeroMiss);
    printf("CLOSED all %lld h=8,b=34 placements under any two decrements, hence every +8 twist.\n",processed);
}
'''
with tempfile.TemporaryDirectory(prefix="egz_h8_") as td:
    src, exe = Path(td, "c.cpp"), Path(td, "c")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

```python
import shutil, subprocess, tempfile
from pathlib import Path

# Fix H={B>=2} and L=Q\H, but NOT the locations of the B=2 cells.
# With p=|L|, exactly z=3h+p-b heavy cells lose two half-terms from
# the nominal cap 7. Independently, d cells can lose one half-term.
# Branch only on minimal combinations of losses that defeat the current
# integral flow, including a double and a single loss on the same cell.
# Start with margins divisible by 8 on both sides, which allows S5 x S5.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using K=unsigned;using U=uint64_t;using V=array<int,5>;using M=array<int,25>;
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}int pc(K x){return __builtin_popcount(x);}
K nextset(K x){K a=bit(x),b=x+a;return b|(((x^b)/a)>>2);}
const K ALL=(1u<<25)-1;
long long C(int n,int k){if(k<0||k>n)return 0;long long a=1;for(int i=1;i<=k;i++)a=a*(n-i+1)/i;return a;}
struct Mar{V a;array<int,32>s;};
vector<Mar> ms;
U tab[5][49][4]={};
void gen(V a,int i,int left){
    if(i==5){if(!left){Mar m={a,{}};for(K s=1;s<32;s++)m.s[s]=m.s[s-bit(s)]+a[ix(s)];
        ms.push_back(m);}return;}
    for(int x=0;x<=left;x+=8){a[i]=x;gen(a,i+1,left-x);}
}
int eligible(V a,int *out){
    int n=0;for(int&x:a)x=min(48,x);
    for(int w=0;w<4;w++){
        U z=tab[0][a[0]][w];for(int i=1;i<5;i++)z&=tab[i][a[i]][w];
        for(;z;z&=z-1)out[n++]=64*w+__builtin_ctzll(z);
    }return n;
}
long long tests,flows,trees,represented,openMass,extraTests,completed;
int curh,curb;K curH;
chrono::steady_clock::time_point start;
void clockcheck(){
    if((++tests&8191)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
        printf("PARTIAL h=%d b=%d complete H-orbits=%lld current H=%u; "
               "labeled placements already processed=%lld certified=%lld open upper bound=%lld\n",
               curh,curb,completed,curH,represented,represented-openMass,openMass);exit(0);
    }
}
bool findflow(const M&u,M*y=nullptr){
    clockcheck();
    V a={},b={};for(int k=0;k<25;k++){a[k/5]+=u[k];b[k%5]+=u[k];}
    int R[210],S[210],nr=eligible(a,R);if(!nr)return false;
    int nc=eligible(b,S);if(!nc)return false;
    int sub[32][5]={};
    for(K s=1;s<31;s++)for(int j=0;j<5;j++)sub[s][j]=sub[s-bit(s)][j]+u[5*ix(s)+j];
    for(int j=0;j<nc;j++){
        auto&c=ms[S[j]].a;int lim[32]={};
        for(int s=1;s<31;s++)for(int k=0;k<5;k++)lim[s]+=min(sub[s][k],c[k]);
        for(int i=0;i<nr;i++){
            auto&r=ms[R[i]];int t=1;while(t<31&&r.s[t]<=lim[t])++t;
            if(t<31)continue;if(!y)return true;
            flows++;
            int g[12][12]={};
            for(int k=0;k<5;k++){g[10][k]=r.a[k];g[k+5][11]=c[k];
                for(int l=0;l<5;l++)g[k][l+5]=u[5*k+l];}
            for(int sent=0;sent<48;){
                int p[12],q[12]={10},n=1;fill(p,p+12,-1);p[10]=10;
                for(int k=0;k<n&&p[11]<0;k++)for(int l=0;l<12;l++)
                    if(p[l]<0&&g[q[k]][l]){p[l]=q[k];q[n++]=l;}
                assert(p[11]>=0);int w=48-sent;
                for(int l=11;l!=10;l=p[l])w=min(w,g[p[l]][l]);
                for(int l=11;l!=10;l=p[l]){g[p[l]][l]-=w;g[l][p[l]]+=w;}sent+=w;
            }
            V rr={},cc={};int total=0;
            for(int k=0;k<25;k++){int x=(*y)[k]=g[5+k%5][k/5];assert(0<=x&&x<=u[k]);
                total+=x;rr[k/5]+=x;cc[k%5]+=x;}
            assert(total==48&&rr==r.a&&cc==c);
            return true;
        }
    }
    return false;
}
K H,occupied;
unordered_set<U> memo;
bool branch(M&u,K Z,K D,int z,int d){
    if(!memo.insert((U(Z)<<25)|D).second)return true;
    K canZ=z?(H&~Z):0,canD=d?(occupied&~D):0;
    M low=u,y;for(K t=canZ;t;t-=bit(t))low[ix(t)]-=2;
    for(K t=canD;t;t-=bit(t))--low[ix(t)];
    if(findflow(low))return true;
    if(!(canZ|canD)||!findflow(u,&y))return false;
    for(K t=canZ|canD;t;t-=bit(t)){
        K k=bit(t);int i=ix(k),slack=u[i]-y[i];
        if((canD&k)&&slack==0){
            --u[i];bool ok=branch(u,Z,D|k,z,d-1);++u[i];if(!ok)return false;
        }
        if((canZ&k)&&slack<2){
            u[i]-=2;bool ok=branch(u,Z|k,D,z-1,d);u[i]+=2;if(!ok)return false;
        }
        if((canZ&canD&k)&&slack==2){
            u[i]-=3;bool ok=branch(u,Z|k,D|k,z-1,d-1);u[i]+=3;if(!ok)return false;
        }
    }
    return true;
}
bool robust(K L,K lights,int z,int d){
    M u={};occupied=H|L|lights;
    for(K t=H;t;t-=bit(t))u[ix(t)]=7;
    for(K t=L;t;t-=bit(t))u[ix(t)]=3;
    for(K t=lights;t;t-=bit(t))u[ix(t)]=1;
    trees++;memo.clear();return branch(u,0,0,z,d);
}
struct Rep{K x;int w;};
vector<M> perms;
vector<Rep> representatives(int h){
    vector<Rep> out;vector<bool>seen(1u<<25);
    for(K x=(1u<<h)-1;x<=ALL;x=nextset(x))if(!seen[x]){
        int w=0;for(auto&p:perms){K v=0;for(K t=x;t;t-=bit(t))v|=1u<<p[ix(t)];
            if(!seen[v]){seen[v]=true;w++;}}
        out.push_back({x,w});
    }return out;
}
K firstH,firstL,firstT;int firstZ;
void run(const Rep&r,int b){
    H=curH=r.x;int h=pc(H),n=25-h,d=2*b-66;
    K bits[17],a=ALL^H;for(int i=0;i<n;i++){bits[i]=bit(a);a-=bits[i];}
    vector<K> lab(1u<<n);for(K x=1;x<lab.size();x++)lab[x]=lab[x-bit(x)]|bits[ix(x)];
    for(int p=max(0,b-3*h);p<=min(18-h,b-2*h);p++){
        int z=3*h+p-b,light=18-h-p;
        if(z<0||z>h)continue;
        long long heavyWays=C(h,z),lightWays=C(n-p,light);
        vector<signed char> state(1u<<n);
        auto test=[&](K x){
            if(!state[x])state[x]=robust(lab[x],0,z,d)?1:-1;
            return state[x]>0;
        };
        auto visit=[&](K x){
            long long weight=r.w*heavyWays;
            if(state[x]!=2){
                if(test(x)){
                    K m=x;
                    for(K t=x;t;t-=bit(t))if(test(m^bit(t)))m^=bit(t);
                    // Cache coverage at this cardinality rather than writing
                    // every superset when the sufficient core is very small.
                    if(!m){fill(state.begin(),state.end(),2);}
                    else{
                        K rest=((1u<<n)-1)^m;
                        for(K t=rest;;t=(t-1)&rest){state[m|t]=2;if(!t)break;}
                    }
                }else{
                    K L=lab[x],free=ALL^(H|L);
                    auto finish=[&](auto&&self,K avail,K chosen,int left)->void{
                        if(!left){
                            extraTests++;
                            if(!robust(L,chosen,z,d)){
                                openMass+=weight;
                                if(!firstH){firstH=H;firstL=L;firstT=chosen;firstZ=z;}
                            }
                            return;
                        }
                        for(;pc(avail)>=left;avail-=bit(avail))
                            self(self,avail-bit(avail),chosen|bit(avail),left-1);
                    };
                    finish(finish,free,0,light);
                }
            }
            represented+=weight*lightWays;
        };
        if(!p)visit(0);
        else for(K x=(1u<<p)-1;x<(1u<<n);x=nextset(x))visit(x);
    }
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);start=chrono::steady_clock::now();
    gen({},0,48);assert(ms.size()==210);
    auto cost=[](V a){int s=0;for(int x:a)s+=(5*x-48)*(5*x-48);return s;};
    stable_sort(ms.begin(),ms.end(),[&](auto&a,auto&b){return cost(a.a)<cost(b.a);});
    for(int i=0;i<5;i++)for(unsigned j=0;j<ms.size();j++)for(int x=ms[j].a[i];x<=48;x++)
        tab[i][x][j/64]|=U(1)<<(j%64);
    V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        M p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];perms.push_back(p);
    }}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
    for(int h:{9,11,10}){
        auto reps=representatives(h);curh=h;
        for(int b:{34,35}){
            curb=b;represented=openMass=completed=trees=flows=extraTests=0;firstH=0;
            for(auto&r:reps){run(r,b);completed++;}
            assert(represented==C(25,18)*C(18,h)*C(18,b-2*h));
            printf("h=%d b=%d complete %lld H-orbits, divisible-margin certified >=%lld/%lld labeled (support,B); "
                   "unresolved upper bound=%lld robust calls=%lld extracted flows=%lld light tests=%lld\n",
                   h,b,completed,represented-openMass,represented,openMass,trees,flows,extraTests);
            if(firstH)printf("First divisible-only open family H=%u outside Q=%u B=0 lights=%u number of B=2 heavies=%d\n",
                             firstH,firstL,firstT,firstZ);
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_drops_") as td:
    src, exe = Path(td, "drops.cpp"), Path(td, "drops")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=278)
```

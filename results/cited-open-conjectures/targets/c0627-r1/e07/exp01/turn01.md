```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint32_t;
using Grid = array<int,25>;
using Clock = chrono::steady_clock;
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
U nextset(U x){U b=x&-x,y=x+b;return y+(((x^y)/b)>>2);}

struct Margin { array<int,5> v; array<int,32> sum; };
vector<Margin> margins;
vector<array<array<uint64_t,5>,49>> ok;
void setup(){
    for(int a=0;a<=48;a++) for(int b=0;b<=48-a;b++)
    for(int c=0;c<=48-a-b;c++) for(int d=0;d<=48-a-b-c;d++){
        int e=48-a-b-c-d;
        // A=(000,011,101,110,111): test all three coordinates directly.
        if(((c+d+e)|(b+d+e)|(b+c+e))&7) continue;
        Margin m{}; m.v={a,b,c,d,e};
        for(int s=1;s<32;s++) m.sum[s]=m.sum[s&(s-1)]+m.v[bit(s)];
        margins.push_back(m);
    }
    sort(margins.begin(),margins.end(),[](const Margin& a,const Margin& b){
        int x=0,y=0;
        for(int i=0;i<5;i++){x+=a.v[i]*a.v[i];y+=b.v[i]*b.v[i];}
        return x<y || (x==y && a.v<b.v);
    });
    ok.resize((margins.size()+63)/64);
    for(unsigned i=0;i<margins.size();i++) for(int j=0;j<5;j++)
        for(int u=margins[i].v[j];u<=48;u++) ok[i/64][u][j]|=uint64_t(1)<<(i%64);
}

// Exact D=0 test: X=2Y. For fixed margins, the row-subset inequalities
// below are equivalent to integral transportation feasibility by max-flow.
bool even(const Grid& u){
    int r[5]={},c[5]={};
    for(int i=0;i<5;i++) for(int j=0;j<5;j++){
        r[i]+=u[5*i+j]; c[j]+=u[5*i+j];
    }
    int ri[2048],ci[2048],nr=0,nc=0;
    for(unsigned w=0;w<ok.size();w++){
        uint64_t x=~uint64_t(0),y=x;
        for(int j=0;j<5;j++){
            x&=ok[w][min(48,r[j])][j]; y&=ok[w][min(48,c[j])][j];
        }
        while(x){ri[nr++]=64*w+__builtin_ctzll(x);x&=x-1;}
        while(y){ci[nc++]=64*w+__builtin_ctzll(y);y&=y-1;}
    }
    if(!nr || !nc) return false;
    int cap[32][5]={};
    for(int s=1;s<31;s++){
        int i=bit(s);
        for(int j=0;j<5;j++) cap[s][j]=cap[s&(s-1)][j]+u[5*i+j];
    }
    for(int j=0;j<nc;j++){
        const auto& C=margins[ci[j]].v;
        int bound[32];
        for(int s=1;s<31;s++){
            int b=0;
            for(int t=0;t<5;t++) b+=min(C[t],cap[s][t]);
            bound[s]=b;
        }
        for(int i=0;i<nr;i++){
            const auto& R=margins[ri[i]].sum;
            int s=1; while(s<31 && R[s]<=bound[s]) ++s;
            if(s==31) return true;
        }
    }
    return false;
}

struct Action {U tab[5][32];};
vector<Action> acts;
void symmetries(){
    array<int,5> p={0,1,2,3,4};
    do{
        array<int,5> q={0,1,2,3,4};
        do{
            for(int tr=0;tr<2;tr++){
                Action a{};
                for(int i=0;i<5;i++) for(int s=1;s<32;s++){
                    int j=bit(s),k=tr?5*q[j]+p[i]:5*p[i]+q[j];
                    a.tab[i][s]=a.tab[i][s&(s-1)]|(1u<<k);
                }
                acts.push_back(a);
            }
        }while(next_permutation(q.begin()+1,q.begin()+4));
    }while(next_permutation(p.begin()+1,p.begin()+4));
}
struct Case {U h,small;int orbit;};
int main(){
    setup(); symmetries();
    if(margins.size()>2048 || acts.size()!=72) return 2;
    const auto start=Clock::now();
    auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    vector<unsigned char> seen(1u<<25);
    vector<Case> sample;
    long long heavies=0,reps=0,base=0,residual=0,badheavies=0,repResidual=0;
    int worst=0;
    bool complete=true;
    for(U h=(1u<<12)-1;h<(1u<<25);h=nextset(h)){
        if(seen[h]) continue;
        if((reps%256)==0 && sec()>195){complete=false;break;}
        int orbit=0;
        for(const auto& a:acts){
            U v=0;
            for(int i=0;i<5;i++) v|=a.tab[i][(h>>(5*i))&31];
            if(!seen[v]){seen[v]=1;orbit++;}
        }
        reps++;heavies+=orbit;
        array<int,12> pos{};
        Grid u{};
        int n=0;
        for(int i=0;i<25;i++) if(h>>i&1){pos[n++]=i;u[i]=5;}
        if(even(u)){base+=orbit;continue;}
        // A minimal sufficient set of 5->7 upgrades closes every superset.
        vector<U> sufficient;
        int misses=0;
        U firstSmall=0;
        for(U sm=7;sm<(1u<<12);sm=nextset(sm)){
            U up=4095^sm;
            bool covered=false;
            for(U t:sufficient) if(!(t&sm)){covered=true;break;}
            if(covered) continue;
            for(int i=0;i<12;i++) u[pos[i]]=5+2*((up>>i)&1);
            if(!even(u)){
                if(!misses) for(int i=0;i<12;i++) if(sm>>i&1) firstSmall|=1u<<pos[i];
                misses++;
                continue;
            }
            U t=up;
            for(U z=up;z;z&=z-1){
                int i=bit(z); u[pos[i]]=5;
                if(even(u)) t^=1u<<i; else u[pos[i]]=7;
            }
            sufficient.push_back(t);
        }
        if(misses){
            badheavies+=orbit;residual+=1LL*misses*orbit;repResidual+=misses;
            if(sample.size()<32 || misses>worst) sample.push_back({h,firstSmall,orbit});
            worst=max(worst,misses);
        }
    }
    printf("heavy sweep complete=%d seconds=%.2f margins=%zu representatives=%lld labeled_heavies=%lld\n",
           complete,sec(),margins.size(),reps,heavies);
    printf("closed_with_12_caps_11_and_no_lights=%lld\n",base);
    printf("of %lld labeled (heavy set, three 11-cells) pairs, %lld have an even witness without lights; %lld need light testing\n",
           220*heavies,220*heavies-residual,residual);
    printf("heavy sets with any residual assignment=%lld; residual assignments on heavy representatives=%lld; max residual per heavy=%d\n",
           badheavies,repResidual,worst);
    if(complete && heavies!=5200300) return 3;

    // Find actual full placements, not just heavy cores, needing nonzero D.
    long long tested=0,miss=0;
    int shown=0,sampled=0;
    for(auto cs:sample){
        if(sec()>242) break;
        Grid u{};array<int,13> out{};int n=0;
        for(int i=0;i<25;i++){
            if(cs.h>>i&1) u[i]=(cs.small>>i&1)?5:7;
            else out[n++]=i;
        }
        int fail=0;U first=0;
        for(U z=63;z<(1u<<13);z=nextset(z)){
            U light=0;
            for(int j=0;j<13;j++){
                u[out[j]]=(z>>j)&1;
                if(u[out[j]]) light|=1u<<out[j];
            }
            tested++;
            if(!even(u)){if(!fail) first=light;fail++;}
        }
        miss+=fail;sampled++;
        if(fail && shown++<8)
            printf("actual D=0 miss: heavy=%u three11=%u six3=%u; %d/1716 light completions miss for this core\n",
                   cs.h,cs.small,first,fail);
    }
    printf("light sweep sampled_cores=%d placements=%lld even_yes=%lld even_no=%lld; bit index = 5*row+col in A order\n",
           sampled,tested,tested-miss,miss);
}
"""
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if not cc:
        print("No C++ compiler; native sweep not run.")
    else:
        subprocess.run([cc, "-O3", "-std=c++17", str(p / "search.cpp"), "-o", str(p / "search")], check=True)
        subprocess.run([str(p / "search")], check=True, timeout=270)
```

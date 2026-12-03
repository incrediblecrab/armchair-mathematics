```python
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
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t;
using Grid=array<int,25>;
using Clock=chrono::steady_clock;
constexpr U ALL=(1u<<25)-1;
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
U nextset(U x){U b=x&-x,y=x+b;return y+(((x^y)/b)>>2);}
struct Margin{array<int,5> v;array<int,32> s;};
vector<Margin> ms;
vector<array<array<uint64_t,5>,49>> ok;
U rect[32][32];
struct Act{U tab[5][32];};
vector<Act> acts;
void init(){
    for(int a=0;a<=48;a++)for(int b=0;b<=48-a;b++)
    for(int c=0;c<=48-a-b;c++)for(int d=0;d<=48-a-b-c;d++){
        int e=48-a-b-c-d;
        if(((c+d+e)|(b+d+e)|(b+c+e))&7)continue;
        Margin m{};m.v={a,b,c,d,e};
        for(int s=1;s<32;s++)m.s[s]=m.s[s&(s-1)]+m.v[bit(s)];
        ms.push_back(m);
    }
    sort(ms.begin(),ms.end(),[](auto& a,auto& b){
        int x=0,y=0;
        for(int i=0;i<5;i++){x+=a.v[i]*a.v[i];y+=b.v[i]*b.v[i];}
        return x<y||(x==y&&a.v<b.v);
    });
    if(ms.size()!=595)abort();
    ok.resize((ms.size()+63)/64);
    for(unsigned i=0;i<ms.size();i++)for(int j=0;j<5;j++)
        for(int t=ms[i].v[j];t<=48;t++)ok[i/64][t][j]|=uint64_t(1)<<(i%64);
    for(int i=1;i<32;i++)for(int j=1;j<32;j++)
        rect[i][j]=rect[i&(i-1)][j]|(U(j)<<(5*bit(i)));
    array<int,5> p={0,1,2,3,4};
    do{
        array<int,5> q={0,1,2,3,4};
        do{
            for(int tr=0;tr<2;tr++){
                Act a{};
                for(int i=0;i<5;i++)for(int s=1;s<32;s++){
                    int j=bit(s),k=tr?5*q[j]+p[i]:5*p[i]+q[j];
                    a.tab[i][s]=a.tab[i][s&(s-1)]|(1u<<k);
                }
                acts.push_back(a);
            }
        }while(next_permutation(q.begin()+1,q.begin()+4));
    }while(next_permutation(p.begin()+1,p.begin()+4));
}
int filter(const int lim[5],int ids[600]){
    int n=0;
    for(unsigned w=0;w<ok.size();w++){
        uint64_t x=~uint64_t(0);
        for(int j=0;j<5;j++)x&=ok[w][min(48,lim[j])][j];
        while(x){ids[n++]=64*w+__builtin_ctzll(x);x&=x-1;}
    }
    return n;
}
bool even(const Grid& u){
    int r[5]={},c[5]={},ri[600],ci[600];
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){r[i]+=u[5*i+j];c[j]+=u[5*i+j];}
    int nr=filter(r,ri),nc=filter(c,ci);
    if(!nr||!nc)return false;
    int cap[32][5]={};
    for(int s=1;s<31;s++)for(int j=0;j<5;j++)
        cap[s][j]=cap[s&(s-1)][j]+u[5*bit(s)+j];
    for(int v=0;v<nc;v++){
        auto& C=ms[ci[v]].v;int bd[32];
        for(int s=1;s<31;s++){
            int b=0;for(int j=0;j<5;j++)b+=min(C[j],cap[s][j]);bd[s]=b;
        }
        for(int w=0;w<nr;w++){
            auto& R=ms[ri[w]].s;int s=1;while(s<31&&R[s]<=bd[s])s++;
            if(s==31)return true;
        }
    }
    return false;
}
U H;int h,qflags,lights;
int occ(int v){return v!=0;}
bool flagged(int i,int v){return (H>>i&1)?v==7:v==3;}
struct Box{Grid lo,hi;};
int prevcap(int v){return v==7?5:v==3?1:0;}

// Feasible half-caps: 5 or 7 on H, 0, 1 or 3 outside H.
// Exactly lights of the latter are nonzero and exactly qflags cells are flagged.
bool reduce(Box& b){
    for(;;){
        int op=0,of=0,qf=0,qp=0,fh=0,ap=0,ao=0;
        for(int i=0;i<25;i++){
            int a=b.lo[i],z=b.hi[i];if(a>z)return false;
            qf+=flagged(i,a);qp+=flagged(i,z);
            if(H>>i&1)fh+=(z==7);
            else{of+=occ(a);op+=occ(z);ap+=(a>0&&z==3);ao+=(a==0&&z==3);}
        }
        if(of>lights||op<lights||qf>qflags||
           fh+ap+min(ao,lights-of)<qflags)return false;
        bool ch=false;
        for(int i=0;i<25;i++){
            int a=b.lo[i],z=b.hi[i];
            if(!(H>>i&1)){
                if(op==lights&&z>0)a=max(a,1);
                if(of==lights&&!b.lo[i])z=0;
            }
            if(qp==qflags&&flagged(i,b.hi[i]))a=b.hi[i];
            if(qf==qflags&&!flagged(i,b.lo[i])&&flagged(i,z))z=prevcap(z);
            if(a>z)return false;
            ch|=(a!=b.lo[i]||z!=b.hi[i]);b.lo[i]=a;b.hi[i]=z;
        }
        if(!ch)return true;
    }
}
// Sufficient simultaneous cut test. For a rectangle W, bound both the
// occupancy and flag counts forced into W by counting allowed cells outside W.
bool robust(const Box& b){
    U lowO=0,highO=0,lowQ=0,highQ=0;
    for(int i=0;i<25;i++){
        U z=1u<<i;
        if(!(H&z)){
            if(b.lo[i])lowO|=z;
            if(b.hi[i])highO|=z;
        }
        if(flagged(i,b.lo[i]))lowQ|=z;
        if(flagged(i,b.hi[i]))highQ|=z;
    }
    int lb[32][32],rl[5],cl[5],ri[600],ci[600];
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        U w=rect[i][j];
        int o=max(pc(w&lowO),lights-pc(~w&highO));
        int maxQout=pc(~w&highQ&H)+min(pc(~w&highQ&~H),lights-o);
        int q=max(pc(w&lowQ),qflags-maxQout);
        lb[i][j]=5*pc(w&H)+o+2*q;
    }
    for(int i=0;i<5;i++){rl[i]=lb[1<<i][31];cl[i]=lb[31][1<<i];}
    int nr=filter(rl,ri),nc=filter(cl,ci);if(!nr||!nc)return false;
    for(int v=0;v<nc;v++){
        auto& C=ms[ci[v]].s;
        bool skip=false;
        for(int j=1;j<31;j++)if(C[j]>lb[31][j]){skip=true;break;}
        if(skip)continue;
        int bd[32];
        for(int i=1;i<31;i++){
            int z=lb[i][31];
            for(int j=1;j<31;j++)z=min(z,48+lb[i][j]-C[j]);
            bd[i]=z;
        }
        for(int w=0;w<nr;w++){
            auto& R=ms[ri[w]].s;int i=1;while(i<31&&R[i]<=bd[i])i++;
            if(i==31)return true;
        }
    }
    return false;
}
Grid example(const Box& b){
    Grid u=b.lo;int n=0,q=0;
    for(int i=0;i<25;i++){n+=!(H>>i&1)&&u[i]!=0;q+=flagged(i,u[i]);}
    for(int pass=0;pass<3;pass++)for(int i=0;i<25&&q<qflags;i++){
        if(flagged(i,u[i])||!flagged(i,b.hi[i]))continue;
        if(H>>i&1){if(pass!=0)continue;u[i]=7;}
        else if(u[i]){if(pass!=1)continue;u[i]=3;}
        else{if(pass!=2||n==lights)continue;u[i]=3;n++;}
        q++;
    }
    for(int i=0;i<25&&n<lights;i++)if(!(H>>i&1)&&!u[i]&&b.hi[i]){u[i]=1;n++;}
    if(n!=lights||q!=qflags)abort();
    return u;
}
Grid miss;
int nodes,rootkind;
Clock::time_point deadline;
// 1: every placement closed; 0: exact D=0 miss; -1: budget, not evidence.
int solve(Box b,int depth){
    if(!reduce(b))return 1;
    if(++nodes>1500||(nodes%32==0&&Clock::now()>deadline))return -1;
    if(even(b.lo)){if(!depth)rootkind=1;return 1;}
    if((!depth||depth%4==0)&&robust(b)){if(!depth)rootkind=2;return 1;}
    Grid u=b.lo;
    for(int i=0;i<25;i++)if(H>>i&1)u[i]=b.hi[i];
    if(!even(u)){
        for(int i=0;i<25;i++)if(!(H>>i&1))u[i]=max(b.lo[i],min(b.hi[i],1));
        if(!even(u)){
            u=b.hi;
            if(!even(u)){
                miss=example(b);if(even(miss))abort();return 0;
            }
        }
    }
    // Shrink a feasible upper cap to a small conjunction of required upgrades.
    // Split disjointly at the first required upgrade absent from a completion.
    for(int pass=0;pass<2;pass++)for(int i=0;i<25;i++){
        if(int((H>>i)&1)!=pass||u[i]==b.lo[i])continue;
        int old=u[i];u[i]=b.lo[i];if(even(u))continue;
        u[i]=old;
        if(old==3&&b.lo[i]==0){u[i]=1;if(!even(u))u[i]=3;}
    }
    for(int i=0;i<25;i++)if(u[i]>b.lo[i]){
        Box child=b;child.hi[i]=prevcap(u[i]);
        int ans=solve(child,depth+1);if(ans!=1)return ans;
        b.lo[i]=u[i];
    }
    return 1;
}
int main(){
    init();
    for(auto spec:vector<pair<int,int>>{{12,94},{11,59},{10,44},{9,39}}){
        h=spec.first;qflags=33-2*h;lights=18-h;
        auto start=Clock::now();deadline=start+chrono::seconds(spec.second);
        vector<unsigned char> seen(1u<<25);
        long long re=0,total=0,yes=0,no=0,budget=0,root[3]={},nn=0;
        int details=0;bool complete=true;
        for(U mask=(1u<<h)-1;mask<=ALL;mask=nextset(mask)){
            if(seen[mask])continue;
            if(Clock::now()>deadline){complete=false;break;}
            H=mask;int orb=0;
            for(auto& a:acts){
                U x=0;for(int i=0;i<5;i++)x|=a.tab[i][(H>>(5*i))&31];
                if(!seen[x]){seen[x]=1;orb++;}
            }
            Box b{};
            for(int i=0;i<25;i++){
                bool on=H>>i&1;b.lo[i]=on?5:0;b.hi[i]=on?7:3;
            }
            nodes=rootkind=0;int ans=solve(b,0);
            re++;total+=orb;nn+=nodes;
            if(ans==1){yes+=orb;root[rootkind]+=orb;}
            else if(ans==-1)budget+=orb;
            else{
                no+=orb;
                if(details++<4){
                    U t=0,m=0,l=0;
                    for(int i=0;i<25;i++){
                        if(miss[i]==7)t|=1u<<i;
                        if(miss[i]==3)m|=1u<<i;
                        if(miss[i]==1)l|=1u<<i;
                    }
                    printf("D0-MISS h=%d H=%u caps15=%u caps7=%u caps3=%u (remaining H have cap11)\n",h,H,t,m,l);
                }
            }
        }
        printf("h=%d complete=%d reps=%lld labeled=%lld all_completions_even=%lld have_an_even_miss=%lld budget_unknown=%lld closed_by_base=%lld closed_by_robust_root=%lld closed_by_branching=%lld nodes=%lld sec=%.2f\n",
               h,complete,re,total,yes,no,budget,root[1],root[2],root[0],nn,chrono::duration<double>(Clock::now()-start).count());
        fflush(stdout);
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "test.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p / "test.cpp"),
                    "-o", str(p / "test")], check=True)
    subprocess.run([str(p / "test")], check=True, timeout=260)
```

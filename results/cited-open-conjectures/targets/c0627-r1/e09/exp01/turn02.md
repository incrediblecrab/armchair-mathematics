```python
import math, shutil, subprocess, tempfile
from pathlib import Path

# Ten B=3 cells. Start with only positive-B cells, so every certificate
# obtained here is independent of where the remaining occupied cells lie.
work = Path(tempfile.mkdtemp(prefix="egz18_front_"))
src = work / "front.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask=uint32_t;
using V=array<int,5>;
using Mat=array<int,25>;
struct Margin {V a;array<int,32> sub;};
vector<Margin> margins;
vector<Mat> perms;
long long calls=0, robustCalls=0, openCount[6][2]={}, bins[2][3]={};
long long choose(int n,int k){
    if(k<0||k>n)return 0;
    long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
void gen(V a,int i,int left){
    if(i==5){
        if(left)return;
        Margin m={a,{}};
        for(int s=1;s<32;s++)m.sub[s]=m.sub[s&(s-1)]+a[__builtin_ctz(s)];
        margins.push_back(m);return;
    }
    for(int j=a[i];j<=left;j+=8){V z=a;z[i]=j;gen(z,i+1,left-j);}
}
void init(){
    for(int t=0;t<8;t++)gen({(-t)&7,t,t,t,(-2*t)&7},0,48);
    assert(margins.size()==595);
    V a={0,1,2,3,4};
    do{
        V b={0,1,2,3,4};
        do{
            for(int t=0;t<2;t++){
                Mat p;
                for(int k=0;k<25;k++)
                    p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];
                perms.push_back(p);
            }
        }while(next_permutation(b.begin()+1,b.begin()+4));
    }while(next_permutation(a.begin()+1,a.begin()+4));
    assert(perms.size()==72);
}
Mask moveMask(Mask h,const Mat&p){
    Mask z=0;for(;h;h&=h-1)z|=1u<<p[__builtin_ctz(h)];return z;
}
Mask extract(const Mat& cap,const V&r,const V&c){
    int a[12][12]={};
    for(int i=0;i<5;i++){
        a[10][i]=r[i];a[i+5][11]=c[i];
        for(int j=0;j<5;j++)a[i][5+j]=cap[5*i+j];
    }
    for(int sent=0;sent<48;){
        int p[12],q[12]={10},end=1;
        fill(p,p+12,-1);p[10]=10;
        for(int i=0;i<end&&p[11]<0;i++)
            for(int j=0;j<12;j++)if(p[j]<0&&a[q[i]][j]){
                p[j]=q[i];q[end++]=j;
            }
        assert(p[11]>=0);
        int w=48-sent;
        for(int j=11;j!=10;j=p[j])w=min(w,a[p[j]][j]);
        for(int j=11;j!=10;j=p[j]){a[p[j]][j]-=w;a[j][p[j]]+=w;}
        sent+=w;
    }
    const int A[5][3]={{0,0,0},{0,1,1},{1,0,1},{1,1,0},{1,1,1}};
    Mask sat=0;int n=0,s[6]={};
    for(int k=0;k<25;k++){
        int y=a[5+k%5][k/5];assert(y>=0&&y<=cap[k]);n+=y;
        if(y&&y==cap[k])sat|=1u<<k;
        for(int j=0;j<3;j++){s[j]+=y*A[k/5][j];s[j+3]+=y*A[k%5][j];}
    }
    assert(n==48);for(int x:s)assert(x%8==0);
    return sat;
}
bool witness(const Mat&cap,Mask* sat=nullptr){
    calls++;
    V row={},col={};int capsub[32][5]={};
    for(int k=0;k<25;k++){row[k/5]+=cap[k];col[k%5]+=cap[k];}
    const Margin *rs[595],*cs[595];int nr=0,nc=0;
    for(const Margin&m:margins){
        bool r=true,c=true;
        for(int i=0;i<5;i++){r&=m.a[i]<=row[i];c&=m.a[i]<=col[i];}
        if(r)rs[nr++]=&m;if(c)cs[nc++]=&m;
    }
    if(!nr||!nc)return false;
    for(int s=1;s<31;s++){
        int i=__builtin_ctz(s);
        for(int j=0;j<5;j++)capsub[s][j]=capsub[s&(s-1)][j]+cap[5*i+j];
    }
    for(int j=0;j<nc;j++){
        int bound[32]={};
        for(int s=1;s<31;s++)for(int k=0;k<5;k++)
            bound[s]+=min(capsub[s][k],cs[j]->a[k]);
        for(int i=0;i<nr;i++){
            int s=1;while(s<31&&rs[i]->sub[s]<=bound[s])s++;
            if(s==31){
                if(sat)*sat=extract(cap,rs[i]->a,cs[j]->a);
                return true;
            }
        }
    }
    return false;
}
bool branch(const Mat&U,Mask D,int left,unordered_set<Mask>&done){
    if(!done.insert(D).second)return true;
    Mat cap=U;
    for(Mask z=D;z;z&=z-1)--cap[__builtin_ctz(z)];
    Mask sat=0;
    if(!witness(cap,left?&sat:nullptr))return false;
    for(sat&=~D;sat;sat&=sat-1)
        if(!branch(U,D|(sat&-sat),left-1,done))return false;
    return true;
}
bool robust(const Mat&U,int d){
    robustCalls++;
    Mat low=U;for(int&x:low)if(x)--x;
    if(witness(low))return true;
    unordered_set<Mask> done;
    return branch(U,0,d,done);
}
void resolve(Mask H,int weight,int h){
    int outside[16],n=0;
    Mat base={};
    for(int k=0;k<25;k++)if(H>>k&1)base[k]=7;else outside[n++]=k;
    assert(n<=16);
    if(robust(base,4))return;
    // Two bits per outside cell encode B=0,1,2; nonzero digits give U=3,5.
    unordered_set<Mask> bad={0};
    for(int level=0;!bad.empty();level++){
        openCount[level][0]+=bad.size();
        openCount[level][1]+=(long long)weight*bad.size();
        unordered_set<Mask> next;
        for(Mask x:bad){
            Mat u=base;int positive=0;
            for(int i=0;i<n;i++){
                int a=(x>>(2*i))&3;
                if(a){u[outside[i]]=2*a+1;positive++;}
            }
            int b=3*h+level;
            if(b==34||b==35){
                if(b==35||!robust(u,2)){
                    int j=b-34;
                    bins[j][0]++;
                    bins[j][1]+=weight;
                    bins[j][2]+=weight*choose(n-positive,18-h-positive);
                    if(bins[j][0]==1)
                        printf("First unresolved positive core b=%d H=%u digits=%u\n",b,H,x);
                }
            }
            if(b==35)continue;
            for(int i=0;i<n;i++){
                Mask one=1u<<(2*i);int a=(x>>(2*i))&3;
                if(a==2||(!a&&positive==18-h))continue;
                Mask z=x+one;
                // Generate once, only when every immediate predecessor failed.
                int first=0;while(((z>>(2*first))&3)==0)first++;
                if(first!=i)continue;
                bool possible=true;
                for(int j=i+1;j<n;j++)
                    if(((z>>(2*j))&3)&&!bad.count(z-(1u<<(2*j)))){
                        possible=false;break;
                    }
                if(!possible)continue;
                Mat v=u;v[outside[i]]=2*(a+1)+1;
                if(!robust(v,4))next.insert(z);
            }
        }
        bad.swap(next);
    }
}
int main(){
    init();const int h=10;
    vector<bool> seen(1u<<25);long long orbits=0,labeled=0;
    for(Mask H=(1u<<h)-1;H<(1u<<25);){
        if(!seen[H]){
            int w=0;
            for(const auto&p:perms){Mask z=moveMask(H,p);if(!seen[z]){seen[z]=true;w++;}}
            resolve(H,w,h);orbits++;labeled+=w;
        }
        Mask a=H&-H,b=H+a;H=b|(((H^b)/a)>>2);
    }
    assert(labeled==choose(25,h));
    printf("H orbits=%lld labeled=%lld, robustness tests=%lld, Hall tests=%lld\n",
           orbits,labeled,robustCalls,calls);
    for(int i=0;i<=5;i++)
        printf("extra B units=%d: open under <=4 decrements: %lld rep-core pairs, %lld labeled cores\n",
               i,openCount[i][0],openCount[i][1]);
    for(int j=0;j<2;j++)
        printf("b=%d: unresolved at actual decrement budget: %lld rep-core pairs, %lld labeled cores, %lld labeled (support,B)\n",
               34+j,bins[j][0],bins[j][1],bins[j][2]);
}
''')
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(work/"front")], check=True)
print("Solver:", work, flush=True)
for b in (34, 35):
    # First choose heavy cells and the other eight occupied positions.
    e = b-30
    ways = sum(math.comb(8, t)*math.comb(8-t, e-2*t) for t in range(e//2+1))
    print("b =", b, "total labeled (support,B) with ten heavies:",
          math.comb(25,10)*math.comb(15,8)*ways, flush=True)
subprocess.run([str(work/"front")], check=True, timeout=276)
```

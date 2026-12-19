```python
from fractions import Fraction
from math import factorial
from pathlib import Path
import tempfile, subprocess

T = 17672631900
def lg(q):
    return (q.numerator // q.denominator).bit_length() - 1
cost = []
for t in range(9):
    z = Fraction(333*t, 106*18)  # lower bound for pi*t/18
    upper = sum((-1)**i*z**(2*i)/factorial(2*i) for i in range(5))
    cost.append(lg((1/upper)**64))
cost += [10**6] + cost[1:][::-1]
for d,den in [(9,48),(18,144)]:
    # B>T/2 and S<=0 implies Q9<=-T/48 or Q18<=-T/144.
    # Absolute trace alias error <= 38*6. Normalize a large product
    # by an affine height change; mod 9 there are two rotation parities.
    budget = lg((Fraction(6*2**37,1)/(Fraction(T,den)-228))**64)
    for j in range(2 if d==9 else 1):
        dp={(0,0):(1,1)}
        for y in range(d):
            nd={}
            for (s,w),(n,L) in dp.items():
                for c in range(min(37-s,16 if d==9 else 8)+1):
                    v=w+c*cost[(j+18//d*y)%18]
                    if v>budget: break
                    key=(s+c,v)
                    a,b=nd.get(key,(0,0))
                    mult=1 if d==18 else 1+min(8,c)-max(0,c-8)
                    nd[key]=(a+n,b+L*mult)
            dp=nd
        print("High-B single centered necessary envelope",d,j,"budget",budget,
              "coarse profiles",sum(n for (s,w),(n,L) in dp.items() if s==37),
              "full lifts",sum(L for (s,w),(n,L) in dp.items() if s==37),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
constexpr I T=17672631900LL;
using H=array<int,18>;
using C=array<int,6>;
using A=array<int,3>;
using Tab=array<array<I,6>,19>;
const int units[]={1,5,7,11,13,17};
vector<A> lifts[25];
H h{},order{};
C base{},seq{};
vector<H> g;
vector<int> other;
I binom_[38][38],st[3][6]{},lab[3][6]{};
int cat;
int f[9][5][2];
I score(){
    I dp[19][18]{};dp[0][0]=1;
    int seen=0;
    for(int y=0;y<18;++y)for(int i=0;i<h[y];++i)
        for(int k=min(++seen,18);k>0;--k){
            for(int s=0;s<y;++s)dp[k][s]+=dp[k-1][s+18-y];
            for(int s=y;s<18;++s)dp[k][s]+=dp[k-1][s-y];
        }
    I S=0;
    for(int s=0;s<18;++s)
        S+=dp[18][s]*(3*(s%2==0)-1)*(36*(s%9==0)-8*(s%3==0)-1);
    return S;
}
struct Row{int y,c;};
Row rows[18];
int nr,suf[19],sa[19],sb[19];
bool test(int i,int rem,int z,int a,int b){
    if(rem==0)return z%9==0 && a>=2 && b>=8;
    if(suf[i]<rem || a+sa[i]<2 || b+sb[i]<8)return false;
    auto [y,c]=rows[i];
    for(int k=min(rem,c/2);k>=max(0,rem-suf[i+1]);--k){
        if(f[c][k][0]<0)continue;
        if(test(i+1,rem-k,z+k*y,a+f[c][k][0],b+f[c][k][1]))return true;
    }
    return false;
}
bool evenforces(){
    nr=0;
    for(int y=0;y<18;++y)if(h[y]>=3)rows[nr++]={y,h[y]};
    sort(rows,rows+nr,[](Row a,Row b){return a.c>b.c;});
    suf[nr]=sa[nr]=sb[nr]=0;
    for(int i=nr-1;i>=0;--i){
        int c=rows[i].c,lim=0,a=0,b=0;
        for(int k=1;k<=c/2;++k)if(f[c][k][0]>=0){
            lim=k;a=max(a,f[c][k][0]);b=max(b,f[c][k][1]);
        }
        suf[i]=suf[i+1]+lim;sa[i]=sa[i+1]+a;sb[i]=sb[i+1]+b;
    }
    return test(0,9,0,0,0);
}
FILE *out;
void split(int i,const vector<int>& tie){
    if(i==6){
        int stab=tie.size();
        for(int t:other){
            int cmp=0;
            for(int y:order)if((cmp=h[y]-h[g[t][y]]))break;
            if(cmp>0)return;
            stab+=cmp==0;
        }
        assert(stab && 108%stab==0);
        I w=108/stab;
        auto hit=[&](int j){++st[cat][j];lab[cat][j]+=w;};
        hit(0);
        I S=score();
        if(S>0)return;
        hit(S==0?2:1);
        if(evenforces()){hit(3);return;}
        hit(4);
        unsigned char buf[19];buf[0]=cat;
        for(int y=0;y<18;++y)buf[1+y]=h[y];
        if(fwrite(buf,1,19,out)!=19){perror("profile output");exit(1);}
        return;
    }
    int r=seq[i];
    vector<int> next;next.reserve(tie.size());
    for(auto X:lifts[base[r]]){
        for(int j=0;j<3;++j)h[r+6*j]=X[j];
        next.clear();bool ok=true;
        for(int t:tie){
            int cmp=0;
            for(int j=0;j<3;++j){int y=r+6*j;if((cmp=h[y]-h[g[t][y]]))break;}
            if(cmp>0){ok=false;break;}if(!cmp)next.push_back(t);
        }
        if(ok)split(i+1,next);
    }
}
void visit(int pos,int rem,const Tab &pre){
    if(pos<5){
        Tab dp=pre;
        for(int c=0;c<=min(rem,24);++c){
            base[pos]=c;visit(pos+1,rem-c,dp);
            for(int k=min(18,38-rem+c);k>0;--k)
                for(int s=0;s<6;++s)dp[k][s]+=dp[k-1][(s+6-pos)%6];
        }
        return;
    }
    if(rem>24)return;
    base[5]=rem;
    for(int u:{1,5})for(int b=0;b<6;++b){
        C q{};for(int y=0;y<6;++y)q[y]=base[(u*y+b)%6];
        if(q<base)return;
    }
    int r6[]={2,1,-1,-2,-1,1};
    I B=T;
    for(int k=0;k<=min(rem,18);++k)for(int s=0;s<6;++s){
        int z=(s+5*k)%6;
        B+=pre[18-k][s]*binom_[rem][k]*(3*(z%2?-1:1)+4*(z%3?-1:2)+12*r6[z]);
    }
    if(2*B>T)return;
    cat=B<=0?0:4*B<=T?1:2;
    iota(seq.begin(),seq.end(),0);
    stable_sort(seq.begin(),seq.end(),[](int a,int b){return base[a]>base[b];});
    for(int i=0;i<6;++i)for(int j=0;j<3;++j)order[3*i+j]=seq[i]+6*j;
    g.clear();other.clear();vector<int> ker;
    for(int u:units)for(int b=0;b<18;++b){
        H p{};bool ok=true;
        for(int y=0;y<18;++y){
            p[y]=(u*y+b)%18;ok &= base[y%6]==base[p[y]%6];
        }
        if(!ok)continue;
        ((u%6==1 && b%6==0)?ker:other).push_back((int)g.size());
        g.push_back(p);
    }
    split(0,ker);
}
int main(int argc,char **argv){
    out=fopen(argv[1],"wb");if(!out)return 1;
    for(int c=0;c<=8;++c)for(int k=0;k<=c/2;++k)
        f[c][k][0]=f[c][k][1]=19;
    constexpr unsigned ALL=(1u<<18)-1;
    for(unsigned m=0;m<=ALL;++m){
        int c=__builtin_popcount(m);if(c>8)continue;
        unsigned d[9]={1};int p=0;
        for(int y=0;y<18;++y)if((m>>y)&1)
            for(int k=++p;k>0;--k)
                d[k]|=((d[k-1]<<y)&ALL)|(d[k-1]>>(18-y));
        for(int k=0;k<=c/2;++k){
            unsigned A=0,P=0;
            for(int j=0;j<9;++j)if(d[2*k]>>(2*j)&1){A|=1u<<j;P|=1u<<(j%3);}
            f[c][k][0]=min(f[c][k][0],__builtin_popcount(P)-1);
            f[c][k][1]=min(f[c][k][1],__builtin_popcount(A)-1);
        }
    }
    for(int a=0;a<=8;++a)for(int b=0;b<=8;++b)
        for(int c=0;c<=8;++c)lifts[a+b+c].push_back({a,b,c});
    for(int n=0;n<38;++n){
        binom_[n][0]=binom_[n][n]=1;
        for(int k=1;k<n;++k)binom_[n][k]=binom_[n-1][k-1]+binom_[n-1][k];
    }
    Tab dp{};dp[0][0]=1;visit(0,37,dp);
    if(fclose(out)){perror("closing profile output");return 1;}
    for(int i=0;i<3;++i){
        printf("B region %d; [all, S<0, S=0, even-forced, unresolved]\n orbits:",i);
        for(int j=0;j<5;++j)printf(" %lld",st[i][j]);
        printf("\n labeled:");for(int j=0;j<5;++j)printf(" %lld",lab[i][j]);puts("");
    }
}
'''
td=Path(tempfile.mkdtemp(prefix="harborth18-"))
exe=td/"low"
subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
               input=src,text=True,check=True)
subprocess.run([str(exe),str(td/"low.bin")],check=True)
print("Checkpoint (19 unsigned bytes per record: B region, then 18 height counts):",td/"low.bin")
```

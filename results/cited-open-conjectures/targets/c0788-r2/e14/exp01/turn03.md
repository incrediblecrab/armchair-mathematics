```python
from pathlib import Path
import shutil
import subprocess
import tempfile

# Everything needed by this run is rebuilt; no checkpoint from another turn is used.
source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using I=int64_t;
using M=uint32_t;
constexpr M ALL=(1u<<18)-1;
constexpr int units[]={1,5,7,11,13,17};
struct DP { I f[20][18]; };
I ch[38][38],negative_,equal_,passed,fail_[4],minscore;
int cap,Y[9],c[18],support_id,examples;
M tail[10][29];
vector<array<int,18>> stab;
bool testrows;
inline M rot(M a,int t){return ((a<<t)&ALL)|(a>>(18-t));}
int weight(int t){return 108*(t==0)-36*(t%9==0)-24*(t%6==0)+8*(t%3==0)-3*(t%2==0)+1;}
void add(DP& a,int y,int n){
    for(int j=min(19,n);j;--j){
        for(int t=0;t<18-y;++t)a.f[j][t]+=a.f[j-1][t+y];
        for(int t=18-y;t<18;++t)a.f[j][t]+=a.f[j-1][t+y-18];
    }
}
M bound_(const DP& d,int q,M p){
    int n=37-q; const I zero[18]={};
    const I *a[15],*b[15]; I mul[15],s=0;
    for(int k=0;k<=q/2;++k){
        int j=18-k;
        a[k]=(j<=n?d.f[j]:zero); b[k]=(j+1<=n?d.f[j+1]:zero);
        mul[k]=ch[q][k]*(2*k==q?1:2);
        s+=mul[k]*(*min_element(a[k],a[k]+18)+*min_element(b[k],b[k]+18));
    }
    if(s>0)return 0;
    if(__builtin_popcount(p)>6)return p;
    M keep=0;
    for(M pp=p;pp;pp&=pp-1){
        int v=__builtin_ctz(pp); I l=0;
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

unsigned char dotlo[81][81],dothi[243][243];
int dot3(int a,int b){int v=0;while(a&&b){v+=(a%3)*(b%3);a/=3;b/=3;}return v%3;}
struct Occ {int lo,hi,par; M ok[3];};
struct Split {int i,b;};
vector<Occ> occ;
vector<Split> splits;
int k_[9],cc[9],yl[9],low_[9],hi_[9],ls[10],hs[10];
M scenarios;
void occdfs(int i,int left,int h){
    if(left<ls[i]||left>hs[i])return;
    if(i==9){
        if(h%18)return;
        Occ o={};int u=1,v=1;
        for(int j=0;j<9;++j){
            if(j<4){o.lo+=u*(k_[j]%3);u*=3;}
            else{o.hi+=v*(k_[j]%3);v*=3;}
            o.par|=(k_[j]&1)<<j;
        }
        o.ok[0]=1; // bit 0: all core rows are pure modulo 3
        for(int j=0;j<(int)splits.size();++j){
            int r=splits[j].i,b=splits[j].b;
            // The exceptional row contains b points of label p+1 and cc-b of p.
            for(int a=max(0,k_[r]-(cc[r]-b));a<=min(b,k_[r]);++a)
                o.ok[(3-a%3)%3]|=1u<<(j+1);
        }
        occ.push_back(o);return;
    }
    for(int a=low_[i];a<=hi_[i];++a){k_[i]=a;occdfs(i+1,left-a,h+a*yl[i]);}
}
// Return 0 for an exclusion valid for EVERY choice of the horizontal coordinates.
// Partial use of a row with b distinct residues mod d gives >=b residues:
// reserve one representative per residue, fix some other points, and use Lemma 2.3.
int rowtest(){
    int s=0;for(int y=0;y<18;++y)if(c[y]){cc[s]=c[y];yl[s++]=y;}
    int best=1;
    for(int cutoff:{4,3,2}){
        int w6=0,w9=0,w18=0;
        splits.clear();occ.clear();
        for(int i=0;i<9;++i){
            if(cc[i]>=cutoff){
                low_[i]=1;hi_[i]=cc[i]-1;
                w6+=(cc[i]-1)/3;w9+=(cc[i]-1)/2;w18+=cc[i]-1;
                for(int b=1;b<=min(6,cc[i]/2);++b)
                    if(cc[i]-b<=6)splits.push_back({i,b});
            }else{
                // Retain one designated point; this row can be used or omitted.
                low_[i]=0;hi_[i]=1;
            }
        }
        if(w6<5||w9<8||w18<17)continue;
        if(splits.size()>=31)abort();
        scenarios=(1u<<(splits.size()+1))-1;
        ls[9]=hs[9]=0;
        for(int i=8;i>=0;--i){ls[i]=ls[i+1]+low_[i];hs[i]=hs[i+1]+hi_[i];}
        occdfs(0,18,0);best=max(best,2);
        if(occ.empty())continue;
        mt19937 gen(781);shuffle(occ.begin(),occ.end(),gen);
        // Kneser now forbids stabilizer indices 6,9,18 for a proper horizontal
        // sumset. Index 2 requires ALL core rows parity-pure. Then projected
        // widths at index 3 equal those at index 6, so index 3 is impossible.
        bool good=true;
        for(int p=0;p<512&&good;++p){
            bool ok=false;
            for(const auto&o:occ)if(!__builtin_parity(unsigned(p&o.par))){ok=true;break;}
            good=ok;
        }
        if(!good)continue;
        best=3;
        // Index 3 requires all core rows pure mod 3, except possibly one with
        // exactly two residues. In this case index 2 is impossible as above.
        // Normalize two base labels to zero by subtracting a+b*y mod 3.
        // Negating all labels lets us orient any minority as p+1.
        int v=1;while(v<9&&(yl[v]-yl[0])%3==0)++v;if(v==9)abort();
        for(int label=0;label<19683&&good;label+=3){
            int t=label;for(int i=0;i<v;++i)t/=3;if(t%3)continue;
            M need=scenarios;
            int lo=label%81,hi=label/81;
            for(const auto&o:occ){
                int r=dotlo[lo][o.lo]+dothi[hi][o.hi];
                need&=~o.ok[r>=3?r-3:r];
                if(!need)break;
            }
            if(need)good=false;
        }
        if(good)return 0;
    }
    return best;
}
void record(I score){
    if(score>0||*max_element(c,c+18)!=cap)return;
    for(const auto&p:stab)for(int i=0;i<18;++i){
        if(c[p[i]]<c[i])return;
        if(c[p[i]]>c[i])break;
    }
    if(score==0)++equal_;else ++negative_;
    minscore=min(minscore,score);
    if(testrows){
        int r=rowtest();
        if(!r)++passed;
        else{
            ++fail_[r];
            if(examples++<5){
                printf("row_unresolved max=%d support=%d stage=%d score=%lld c=",cap,support_id,r,(long long)score);
                for(int x:c)printf("%d",x);puts("");
            }
        }
    }
}
void dfs(const DP& d,int i,int q,int sum,M p){
    p&=rot(tail[i][q],sum);if(!p)return;
    if(i==7){
        int y=Y[7],z=Y[8];
        for(int a=max(0,q-cap+1);a<=min(q,cap-1);++a){
            int b=q-a;if(!(p>>( (sum+a*y+b*z)%18 )&1))continue;
            I s=0;
            for(int j=0;j<=a;++j)for(int k=0;k<=b;++k)
                s+=ch[a][j]*ch[b][k]*d.f[18-j-k][(j*y+k*z)%18];
            c[y]=1+a;c[z]=1+b;record(s);
        }
        c[y]=c[z]=1;return;
    }
    if(i>=2&&q<=21&&!(p=bound_(d,q,p)))return;
    int y=Y[i];DP work=d;
    for(int a=0;a<=min(cap-1,q);++a){
        if(q-a<=(8-i)*(cap-1)){
            c[y]=1+a;dfs(work,i+1,q-a,(sum+a*y)%18,p);
        }
        if(a<min(cap-1,q))add(work,y,38-q+a);
    }
    c[y]=1;
}
void run(int mask){
    stab.clear();fill(c,c+18,0);
    for(int u:units)for(int t=0;t<18;++t){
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
int main(int argc,char**argv){
    cap=atoi(argv[1]);testrows=atoi(argv[2]);double secs=atof(argv[3]);
    ch[0][0]=1;for(int n=1;n<=37;++n){ch[n][0]=1;for(int k=1;k<=n;++k)ch[n][k]=ch[n-1][k-1]+ch[n-1][k];}
    for(int a=0;a<243;++a)for(int b=0;b<243;++b){
        dothi[a][b]=dot3(a,b);if(a<81&&b<81)dotlo[a][b]=dothi[a][b];
    }
    vector<char> seen(1<<18);vector<int> reps;
    for(int m=0;m<1<<18;++m)if(!seen[m]&&__builtin_popcount((unsigned)m)==9){
        reps.push_back(m);
        for(int u:units){
            M v=0;for(int i=0;i<18;++i)if(m>>i&1)v|=1u<<(u*i%18);
            for(int t=0;t<18;++t)seen[rot(v,t)]=1;
        }
    }
    if(reps.size()!=471||accumulate(seen.begin(),seen.end(),0)!=48620)return 2;
    auto start=chrono::steady_clock::now();int done=0;
    for(int m:reps){
        support_id=done;run(m);++done;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs)break;
    }
    printf("max=%d supports=%d/471 neg=%lld eq=%lld min=%lld row_tests_on=%d universally_excluded=%lld unresolved_width=%lld unresolved_occ_or_parity=%lld unresolved_mod3=%lld seconds=%.3f\n",
       cap,done,(long long)negative_,(long long)equal_,(long long)minscore,int(testrows),
       (long long)passed,(long long)fail_[1],(long long)fail_[2],(long long)fail_[3],
       chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
    if(cap==5&&done==471&&(negative_!=1290||equal_||minscore!=-6694960788LL))return 3;
}
'''
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    cpp, exe = path / "test.cpp", path / "test"
    cpp.write_text(source)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
    for m, rows, seconds in [(5, 1, 42), (6, 1, 98), (7, 0, 100)]:
        subprocess.run([str(exe), str(m), str(rows), str(seconds)], check=True)
```

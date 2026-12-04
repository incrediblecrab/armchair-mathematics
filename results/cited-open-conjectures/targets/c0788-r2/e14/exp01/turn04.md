```python
from pathlib import Path
import tempfile, subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using I=int64_t;
using M=unsigned;
constexpr int U[]={1,5,7,11,13,17};
constexpr M ALL=(1u<<18)-1;
M rot(M a,int t){return ((a<<t)&ALL)|(a>>(18-t));}
int w(int s){return 108*(s==0)-36*(s%9==0)-24*(s%6==0)+8*(s%3==0)-3*(s%2==0)+1;}
I score(const int *c){
    I a[19][18]={};a[0][0]=1;
    for(int y=0;y<18;++y)for(int b=0;b<c[y];++b)
        for(int j=18;j;--j)for(int t=0;t<18;++t)a[j][t]+=a[j-1][(t+18-y)%18];
    I s=0;for(int t=0;t<18;++t)s+=a[18][t]*w(t);return s;
}
int Y[]={0,1,2,6,7,8,12,13,14},C[]={2,5,4,3,5,5,3,5,5},K[9],P[9];
vector<array<int,9>> occ;
void os(int i,int n,int s){
    if(n>18)return;
    if(i==9){if(n==18&&s%18==0){array<int,9>a;copy(K,K+9,a.begin());occ.push_back(a);}return;}
    for(int k=1;k<C[i];++k){K[i]=k;os(i+1,n+k,s+k*Y[i]);}
}
int cellsize[10],cy[10],cr[10],nc,ww[7][7][3];
bool c6(int i,int n,int h,int r,int a,int b,int c){
    if(i==nc)return n==18&&h%18==0&&r%3==0&&a>=1&&b>=2&&c>=5;
    int L=cellsize[i];
    for(int k=0;k<=min(18-n,L);++k){
        int *v=ww[L][k];
        if(c6(i+1,n+k,h+k*cy[i],r+k*cr[i],a+v[0],b+v[1],c+v[2]))return true;
    }
    return false;
}
void solve5(){
    for(int L=1;L<=6;++L)for(int k=0;k<=L;++k){
        int ds[]={2,3,6};
        for(int z=0;z<3;++z){
            int d=ds[z],mn=d;
            for(int m=0;m<64;++m)if(__builtin_popcount((unsigned)m)==L){
                unsigned seen=0;
                for(int s=m;;s=(s-1)&m){
                    if(__builtin_popcount((unsigned)s)==k){
                        int t=0;for(int j=0;j<6;++j)if(s>>j&1)t+=j;
                        seen|=1u<<(t%d);
                    }
                    if(!s)break;
                }
                mn=min(mn,__builtin_popcount(seen));
            }
            ww[L][k][z]=mn-1;
        }
    }
    os(0,0,0);
    int paritybad=0;for(int p=0;p<512;++p){
        bool ok=false;for(auto &k:occ){
            int s=0;for(int i=0;i<9;++i)if(p>>i&1)s+=k[i];
            if(!(s&1)){ok=true;break;}
        }
        paritybad+=!ok;
    }
    int profile[18]={};for(int i=0;i<9;++i)profile[Y[i]]=C[i];
    I S=score(profile);assert(S==-177836700);
    // x -> x+a+b*y and global negation preserve this triple as an unordered
    // triple. Fix the two base labels at heights 0 and 1; orient the minority +1.
    int tried=0,fail=0,triple=0,cancel=0;
    for(int ex=-1;ex<9;++ex)for(int b=(ex<0?0:1);b<=(ex<0?0:C[ex]/2);++b)
    for(int v=0;v<2187;++v){
        ++tried;int t=v;P[0]=P[1]=0;
        for(int i=2;i<9;++i){P[i]=t%3;t/=3;}
        bool ok=false;
        for(auto& k:occ){
            int r=0;for(int i=0;i<9;++i)r+=k[i]*P[i];
            int lo=ex<0?0:max(0,k[ex]-C[ex]+b),hi=ex<0?0:min(b,k[ex]);
            for(int a=lo;a<=hi;++a)if((r+a)%3==0){ok=true;break;}
            if(ok)break;
        }
        if(ok)continue;
        ++fail;nc=0;
        for(int i=0;i<9;++i){
            cy[nc]=Y[i];cr[nc]=P[i];cellsize[nc++]=C[i]-(ex==i?b:0);
            if(ex==i){cy[nc]=Y[i];cr[nc]=(P[i]+1)%3;cellsize[nc++]=b;}
        }
        I H=S;
        for(int a:{1,2}){
            int e[18]={};
            for(int j=0;j<nc;++j)e[(cy[j]+6*a*cr[j])%18]+=cellsize[j];
            H+=score(e);
        }
        if(H<3*S||H>0)continue;
        ++triple;
        if(c6(0,0,0,0,0,0,0))++cancel;
        else printf("UNRESOLVED ex=%d b=%d labelcode=%d H=%lld\n",ex,b,v,(long long)H);
    }
    printf("max5 last profile S=%lld all-partial height-cancelling occupancies=%zu paritybad=%d normalized_mod3_cases=%d fail_row=%d pass_closed_triple=%d excluded_by_C6=%d\n",
           (long long)S,occ.size(),paritybad,tried,fail,triple,cancel);
}

// Diagnose the only possible index-6 Kneser obstruction for all-partial rows.
// Sum ceil(c/3) <= 13, hence exactly 13 and 2 unused slots. Four excess
// cells mean either four double-cell rows, or one triple and two doubles.
int ys[9],qcell[9],cc[9],doneExamples;
I counts[3][2][2]; // max-5..7, triple-cell row absent/present, middle feasible?
bool middle(){
    M dp[19]={1};int top=0,base=0,h=0;
    for(int i=0;i<9;++i){
        int lo=cc[i]==1?0:qcell[i]==1?1:2, hi=cc[i]==1?1:cc[i]-lo;
        base+=lo;h+=lo*ys[i];
        int delta=hi-lo;
        for(int j=min(18,top+delta);j;--j)
            for(int k=max(1,j-top);k<=min(delta,j);++k)
                dp[j]|=rot(dp[j-k],(k*ys[i])%18);
        top=min(18,top+delta);
    }
    return base<=18 && ((dp[18-base]>>((18-h%18)%18))&1);
}
void defects(){
    for(int i=0;i<9;++i)for(int j=i;j<9;++j){
        int mx=0,trip=0;bool ok=true;
        for(int a=0;a<9;++a){
            cc[a]=3*qcell[a]-(a==i)-(a==j);mx=max(mx,cc[a]);trip|=qcell[a]==3;
            if(cc[a]<1||cc[a]>7)ok=false;
        }
        if(!ok||mx<5)continue;
        bool f=middle();++counts[mx-5][trip][f];
        if(!f&&doneExamples++<4){
            printf("no-middle c=");int p=0;
            for(int y=0;y<18;++y){if(p<9&&ys[p]==y)printf("%d",cc[p++]);else printf("0");}
            puts("");
        }
    }
}
void templates(int a,int extra){
    if(extra<0||extra>2*(9-a))return;
    if(a==9){defects();return;}
    for(int d=0;d<=min(2,extra);++d){qcell[a]=1+d;templates(a+1,extra-d);}
}
void bad6(){
    // Enumerate each local projected horizontal shape and every legal split
    // of its capacity into the occupied mod-6 cells (at most three per cell).
    // If even one row gains one residue over qcell, Kneser excludes index 6.
    for(int c=4;c<=7;++c){
        int q=(c+2)/3,kept=0,p3=0,p2=0,other=0;
        for(int code=0;code<4096;++code){
            int z=code,sz=0,m=0;vector<int>a;
            for(int r=0;r<6;++r){int l=z%4;z/=4;sz+=l;if(l)m|=1<<r;while(l--)a.push_back(r);}
            if(sz!=c||__builtin_popcount((unsigned)m)!=q)continue;
            bool small=false;
            for(int k=2;k<=c-2;++k){
                int s=0;
                for(int t=0;t<(1<<c);++t)if(__builtin_popcount((unsigned)t)==k){
                    int h=0;for(int i=0;i<c;++i)if(t>>i&1)h+=a[i];
                    s|=1<<(h%6);
                }
                if(__builtin_popcount((unsigned)s)<=q)small=true;
            }
            if(!small)continue;
            ++kept;
            int m3=0,m2=0;for(int j=0;j<6;++j)if(m>>j&1){m3|=1<<(j%3);m2|=1<<(j%2);}
            if(__builtin_popcount((unsigned)m3)==1)++p3;
            else if(__builtin_popcount((unsigned)m2)==1)++p2;
            else ++other;
        }
        printf("width-tight local shapes size=%d vectors=%d pure3=%d pure2_not3=%d neither=%d\n",c,kept,p3,p2,other);
    }
    vector<char>seen(1<<18);int nr=0;
    for(int m=0;m<(1<<18);++m)if(!seen[m]&&__builtin_popcount((unsigned)m)==9){
        for(int u:U){
            M v=0;for(int y=0;y<18;++y)if(m>>y&1)v|=1u<<(u*y%18);
            for(int t=0;t<18;++t)seen[rot(v,t)]=1;
        }
        int j=0;for(int y=0;y<18;++y)if(m>>y&1)ys[j++]=y;
        templates(0,4);++nr;
    }
    printf("support reps=%d; labelled distributions on each representative, no score filter, no stabilizer quotient\n",nr);
    for(int i=0;i<3;++i)for(int j=0;j<2;++j)
        printf("max=%d triplecell=%d no_middle=%lld middle_exists=%lld\n",i+5,j,(long long)counts[i][j][0],(long long)counts[i][j][1]);
}
int main(){solve5();bad6();}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"a.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(p/"a.cpp"),"-o",str(p/"a")],check=True)
    subprocess.run([str(p/"a")],check=True,timeout=265)
```

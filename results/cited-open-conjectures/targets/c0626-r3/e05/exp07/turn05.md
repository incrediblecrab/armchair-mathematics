```python
import math, subprocess, tempfile
from pathlib import Path

# Rebuild a last-stage table and compute its actual indexed histogram.
# Cross-check one nonadditive twist by a separate DP directly in C_9^5.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=unsigned __int128;
using A=array<int,13>;
string dec(Z x){string s; do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
int plus3[243][243],minus3[243],E[13],g[13][5],p3[5]={1,3,9,27,81},eg[13];
int C[9][9],ch[4],X[13],supp;
struct Word { A t{}; int size=0,need=0; };
struct Floor { A b{}; int ban=0; };
vector<Floor> fs;
vector<Word> words;
vector<int> triples;
void genfloor(int i,int rem,Floor f){
    if(i==13){if(!rem)fs.push_back(f);return;}
    for(int j=0;j<=min(2,rem);j++){
        Floor a=f;a.b[i]=2-j;
        if(j>=1)a.ban|=1<<(13+i);
        if(j==2)a.ban|=1<<i;
        genfloor(i+1,rem-j,a);
    }
}
bool support(int m){
    int par[10];iota(par,par+10,0);
    auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
    int n=0,k=0;
    for(int e=0;e<24;e++)if(m>>e&1){
        int r=e/6,c=e%6,a=root(r),h=root(4+c);
        if(a!=h)par[a]=h;
        else {if(k==4)return false;ch[k++]=n;}
        E[n++]=e;
    }
    if(k!=4)return false;
    for(int i=0;i<13;i++){
        int r=E[i]/6,c=E[i]%6;
        fill(g[i],g[i]+5,0);
        g[i][r/2]=1-2*(r%2);g[i][2+c/2]=1-2*(c%2);
        eg[i]=0;for(int j=0;j<5;j++)eg[i]+=p3[j]*((g[i][j]+3)%3);
    }
    return true;
}
void kernel(){
    int a[6][13]{},rank=0;vector<int> piv,freecol;
    for(int j=0;j<13;j++){
        a[0][j]=1;
        for(int i=1;i<=5;i++)a[i][j]=(3+g[j][i-1])%3;
    }
    for(int j=0;j<13;j++){
        int i=rank;while(i<6&&!a[i][j])i++;
        if(i==6){freecol.push_back(j);continue;}
        swap(a[i],a[rank]);int h=a[rank][j];
        for(int&v:a[rank])v=v*h%3;
        for(i=0;i<6;i++)if(i!=rank){
            h=3-a[i][j];for(int c=0;c<13;c++)a[i][c]=(a[i][c]+h*a[rank][c])%3;
        }
        piv.push_back(j);rank++;
    }
    assert(rank==6);
    words.clear();triples.clear();
    for(int id=0;id<2187;id++){
        Word w;int n=id;
        for(int j:freecol){w.t[j]=n%3;n/=3;}
        for(int i=0;i<6;i++){
            int s=0;for(int j:freecol)s+=a[i][j]*w.t[j];
            w.t[piv[i]]=(3-s%3)%3;
        }
        for(int j=0;j<13;j++){
            w.size+=w.t[j];
            if(w.t[j])w.need|=1<<j;
            if(w.t[j]==2)w.need|=1<<(13+j);
        }
        if(w.size==15)triples.push_back(w.need);
        words.push_back(w);
    }
}
int peak(const A& b){
    unsigned char d[11][243]{};d[0][0]=1;
    int n=0;
    for(int i=0;i<13;i++)for(int j=0;j<b[i];j++){
        n++;
        for(int l=min(n,10);l>0;l--)for(int s=0;s<243;s++)
            d[l][plus3[eg[i]][s]]|=d[l-1][s];
    }
    int ma=0;
    for(int l=5;l<=10;l++)ma=max(ma,accumulate(d[l],d[l]+243,0));
    return ma;
}
void find_table(){
    for(supp=0;supp<(1<<24);supp++){
        if(__builtin_popcount((unsigned)supp)!=13||!support(supp))continue;
        kernel();
        for(const auto&f:fs){
            bool hit=false;
            for(int t:triples)if(!(t&f.ban)){hit=true;break;}
            if(hit||peak(f.b)!=162)continue;
            for(int i=0;i<13;i++)X[i]=3*f.b[i]+2-(i==0);
            return;
        }
    }
    assert(false);
}
Z H[81][243]{};
void histogram(){
    for(const auto&w:words){
        int u=0,base=0,l=(45-w.size)/3;
        assert(w.size%3==0);
        bool valid=true;for(int i=0;i<13;i++)if(w.t[i]>X[i])valid=false;
        if(!valid)continue;
        for(int j=0;j<4;j++)u+=p3[j]*w.t[ch[j]];
        for(int j=0;j<5;j++){
            int s=0;for(int i=0;i<13;i++)s+=g[i][j]*w.t[i];
            assert(s%3==0);base+=p3[j]*((s/3%3+3)%3);
        }
        Z d[2][16][243]{};d[0][0][0]=1;int cur=0,n=0;
        for(int i=0;i<13;i++){
            auto &a=d[cur],&b=d[cur^1];memset(b,0,sizeof b);
            int cap=(X[i]-w.t[i])/3;
            for(int k=0;k<=min(l,n);k++)for(int s=0;s<243;s++)if(a[k][s]){
                int t=s;
                for(int h=0;h<=cap&&h+k<=l;h++){
                    b[h+k][t]+=a[k][s]*C[X[i]][w.t[i]+3*h];
                    t=plus3[t][eg[i]];
                }
            }
            n+=cap;cur^=1;
        }
        for(int s=0;s<243;s++)H[u][plus3[s][base]]+=d[cur][l][s];
    }
}
Z direct(){
    static Z d[46][59049];d[0][0]=1;int n=0;
    vector<int> dest(59049);
    for(int i=0;i<13;i++){
        for(int s=0;s<59049;s++){
            int t=s,v=0,q=1;
            for(int j=0;j<5;j++){
                int lift=g[i][j]+(j<4&&ch[j]==i?3:0);
                v+=q*((t%9+lift+9)%9);q*=9;t/=9;
            }
            dest[s]=v;
        }
        for(int h=0;h<X[i];h++){
            n++;
            for(int l=min(45,n);l>=1;l--)for(int s=0;s<59049;s++)
                d[l][dest[s]]+=d[l-1][s];
        }
    }
    assert(n==85);return d[45][0];
}
int main(){
    for(int x=0;x<243;x++)for(int y=0;y<243;y++){
        int s=0;for(int q:p3)s+=q*((x/q%3+y/q%3)%3);
        plus3[x][y]=s;if(!s)minus3[x]=y;
    }
    for(int n=0;n<=8;n++){C[n][0]=C[n][n]=1;for(int k=1;k<n;k++)C[n][k]=C[n-1][k-1]+C[n-1][k];}
    genfloor(0,6,Floor{});find_table();
    printf("support %d; row-major cell IDs:",supp);for(int e:E)printf(" %d",e);
    printf("\ncapacities:");for(int x:X)printf(" %d",x);
    printf("\nchord cell IDs:");for(int i:ch)printf(" %d",E[i]);puts("");
    histogram();
    Z total=0,nt=0,lower=0;int nonempty=0;
    for(int u=0;u<81;u++){
        for(Z v:H[u]){total+=v;nonempty+=v!=0;}
        nt+=H[u][minus3[u]];
        lower+=(u?*min_element(H[u],H[u]+243):H[0][0]);
    }
    Z actual=direct();assert(nt==actual);
    printf("H nonempty %d/19683; sum %s; H(0,0) %s; uniform lower bound %s\n",
           nonempty,dec(total).c_str(),dec(H[0][0]).c_str(),dec(lower).c_str());
    printf("V=(I4;0) explicit histogram N45 %s; indexed DP N45 %s\n",
           dec(nt).c_str(),dec(actual).c_str());
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "audit.cpp").write_text(src)
    subprocess.run(["c++", "-O3", "-std=c++17", "audit.cpp", "-o", "audit"], cwd=p, check=True)
    subprocess.run(["./audit"], cwd=p, timeout=270, check=True)
per_support = sum((-1)**j * math.comb(13,j) * math.comb(31-8*j,12) for j in range(3))
print("Capacity count per support and total:", per_support, per_support*1996152)
```

```python
import subprocess, tempfile
from pathlib import Path

# Only marked templates with a heavy survivor in turn 3.
data = """19 49 35 50 768 3540
22 21 7 19 544 612
7 11 13 14 48 204
19 21 35 50 768 72
19 38 35 50 768 76
22 21 19 50 768 126
38 42 35 37 768 56
7 11 35 13 768 408
22 21 19 59 768 12
19 21 25 49 544 271
38 42 35 50 768 31
7 13 19 35 768 6
7 11 19 37 768 10
7 11 19 61 544 64
19 35 37 52 768 146
47 41 37 38 768 80
"""
src = r'''
#include <cstdio>
#include <vector>
#include <algorithm>
#include <array>
using namespace std;
constexpr int mask=3*37449;
struct E{int s,l;};
E tab[5][256];
int p[4],m,want,cap[10],cols[4],id;
unsigned char hit[15][1<<17],bad2[1<<17];
vector<int> cand[4],lights,sump;
long long nh,n1,n2,a1,a2,largest;
void screen(int n){
    ++nh;
    vector<int> ok;
    for(int c:lights){
        bool fail=false;
        for(int i=0;i<n&&!fail;++i){
            auto [s,l]=tab[4][i];fail=hit[l+1][(s+c)&mask];
        }
        if(!fail)ok.push_back(c);
    }
    if(ok.empty())return;
    ++n1;a1+=ok.size();
    // Two different light types may have the same negative barycentric column.
    for(int c:sump){
        bool fail=false;
        for(int i=0;i<n&&!fail;++i){
            auto [s,l]=tab[4][i];fail=hit[l+2][(s+c)&mask];
        }
        bad2[c]=fail;
    }
    long long pairs=0;
    for(unsigned i=0;i<ok.size();++i)for(unsigned j=0;j<=i;++j)
        pairs+=!bad2[(ok[i]+ok[j])&mask];
    if(pairs)++n2;
    a2+=pairs;largest=max(largest,pairs);
}
void dfs(int d,int n){
    if(d==4){screen(n);return;}
    for(int c:cand[d]){
        bool bad=false;int step=0;
        for(int k=1;k<=cap[d+6]&&!bad;++k){
            step=(step+c)&mask;
            for(int i=0;i<n;++i){
                auto a=tab[d][i];int s=(step+a.s)&mask,l=a.l+k;
                if(hit[l][s]){bad=true;break;}
                tab[d+1][k*n+i]={s,l};
            }
        }
        if(!bad){
            copy_n(tab[d],n,tab[d+1]);cols[d]=c;
            dfs(d+1,n*(cap[d+6]+1));
        }
    }
}
int main(){
    long long total[5]={};
    while(scanf("%d%d%d%d%d%d",p,p+1,p+2,p+3,&m,&want)==6){
        for(int i=0;i<10;++i)cap[i]=3-((m>>i)&1);
        for(auto&v:cand)v.clear();
        lights.clear();sump.clear();
        for(int a=0;a<4096;++a){
            int c=0,par=0,wt=0;bool ok=true;
            for(int i=0;i<6;++i){
                int v=(a>>(2*i))&3;
                c|=v<<(3*i);par|=(v&1)<<i;wt+=v;ok&=v<=cap[i];
            }
            for(int l=0;l<=14;++l)hit[l][c]=ok&&(l+wt==4||l+wt==20);
            if(wt%4==2)sump.push_back(c);
            if(wt%4==3){
                lights.push_back(c);
                for(int j=0;j<4;++j)if(par==p[j])cand[j].push_back(c);
            }
        }
        nh=n1=n2=a1=a2=largest=0;dfs(0,1);
        if(nh!=want)return 2;
        long long a[]={nh,n1,a1,n2,a2};
        printf("template %2d: ",id++);
        for(int j=0;j<5;++j){total[j]+=a[j];printf("%lld ",a[j]);}
        printf("maxPairs=%lld\n",largest);
    }
    printf("TOTAL [heavy,heavy+one,oneAssignments,heavy+two,jointAssignments]:");
    for(auto x:total)printf(" %lld",x);
    puts("");
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d)
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],input=data,text=True,cwd=w,check=True,timeout=240)
```

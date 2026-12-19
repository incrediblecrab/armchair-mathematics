```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Start with the maximum possible number of B=3 cells at b=34: eleven.
# Test the heavy cells alone, so a success covers every placement of the
# other seven cells. Use only actual symmetries of the mod-8 margin test.
work = Path(tempfile.mkdtemp(prefix="egz18_"))
source = work / "heavy.cpp"
source.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=array<int,5>;
using Mat=array<int,25>;
using Mask=unsigned;
const V v={-1,1,1,1,-2};
vector<V> margins;
void gen(V x,int i,int left,int q){
    if(i==5){if(!left)margins.push_back(x);return;}
    for(int a=x[i];a<=left;a+=q){
        V z=x; z[i]=a; gen(z,i+1,left-a,q);
    }
}
void init(int q){
    margins.clear();
    for(int t=0;t<q;t++){
        V x;for(int i=0;i<5;i++)x[i]=(v[i]*t%q+q)%q;
        gen(x,0,6*q,q);
    }
}
vector<V> bounded(const V &s){
    vector<V> ans;
    for(const auto &m:margins){
        bool ok=true; for(int i=0;i<5;i++)if(m[i]>s[i]){ok=false;break;}
        if(ok)ans.push_back(m);
    }
    int total=accumulate(s.begin(),s.end(),0);
    auto score=[&](const V&m){
        int z=0,n=accumulate(m.begin(),m.end(),0);
        for(int i=0;i<5;i++)z+=abs(total*m[i]-n*s[i]);
        return z;
    };
    stable_sort(ans.begin(),ans.end(),[&](const V&a,const V&b){return score(a)<score(b);});
    return ans;
}
bool flow(const Mat &cap,const V &r,const V &c,Mat &y){
    int a[12][12]={},n=accumulate(r.begin(),r.end(),0);
    for(int i=0;i<5;i++){
        a[10][i]=r[i];a[5+i][11]=c[i];
        for(int j=0;j<5;j++)a[i][5+j]=cap[5*i+j];
    }
    for(int sent=0;sent<n;){
        int p[12],queue[12]={10},end=1;
        fill(p,p+12,-1);p[10]=10;
        for(int k=0;k<end && p[11]<0;k++)
            for(int j=0;j<12;j++)if(p[j]<0 && a[queue[k]][j]){
                p[j]=queue[k];queue[end++]=j;
            }
        if(p[11]<0)return false;
        int w=n-sent;
        for(int j=11;j!=10;j=p[j])w=min(w,a[p[j]][j]);
        for(int j=11;j!=10;j=p[j]){a[p[j]][j]-=w;a[j][p[j]]+=w;}
        sent+=w;
    }
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)y[5*i+j]=a[5+j][i];
    return true;
}
bool witness(const Mat &cap,Mat &y){
    V rows={},cols={};
    for(int k=0;k<25;k++){rows[k/5]+=cap[k];cols[k%5]+=cap[k];}
    auto rs=bounded(rows),cs=bounded(cols);
    for(const V&r:rs)for(const V&c:cs)if(flow(cap,r,c,y)){
        const int A[5][3]={{0,0,0},{0,1,1},{1,0,1},{1,1,0},{1,1,1}};
        int s[6]={},n=0;
        for(int k=0;k<25;k++){
            assert(0<=y[k] && y[k]<=cap[k]);n+=y[k];
            for(int j=0;j<3;j++){s[j]+=y[k]*A[k/5][j];s[j+3]+=y[k]*A[k%5][j];}
        }
        assert(n==48);for(int x:s)assert(x%8==0);
        return true;
    }
    return false;
}
vector<Mat> perms;
void sym(){
    V r={0,1,2,3,4};
    do{
        V c={0,1,2,3,4};
        do{
            for(int t=0;t<2;t++){
                Mat p;
                for(int k=0;k<25;k++){
                    int i=r[k/5],j=c[k%5];
                    p[k]=t?5*j+i:5*i+j;
                }
                perms.push_back(p);
            }
        }while(next_permutation(c.begin()+1,c.begin()+4));
    }while(next_permutation(r.begin()+1,r.begin()+4));
}
Mask move_mask(Mask a,const Mat&p){
    Mask z=0;for(;a;a&=a-1)z|=1u<<p[__builtin_ctz(a)];return z;
}
set<Mask> done;
int best;Mask bad;
void search(Mask H,Mask D){
    int depth=__builtin_popcount(D);
    if(depth>=best || !done.insert(D).second)return;
    Mat cap={},y;
    for(int k=0;k<25;k++)if(H>>k&1)cap[k]=7-(D>>k&1);
    if(!witness(cap,y)){best=depth;bad=D;return;}
    if(depth==4)return;
    for(int k=0;k<25;k++)if(cap[k]==7 && y[k]==7)search(H,D|(1u<<k));
}
int main(int argc,char**argv){
    int h=argc>1?atoi(argv[1]):11;
    init(8);sym();assert(margins.size()==595 && perms.size()==72);
    vector<bool> seen(1u<<25);
    long long counts[7][2]={};
    Mask firstH[7]={},firstD[7]={};
    for(Mask H=(1u<<h)-1;H<(1u<<25);){
        if(!seen[H]){
            int weight=0;
            for(const auto &p:perms){
                Mask z=move_mask(H,p);
                if(!seen[z]){seen[z]=true;weight++;}
            }
            Mat cap={},y;
            for(int k=0;k<25;k++)if(H>>k&1)cap[k]=6;
            int bin=6;bad=0;
            if(!witness(cap,y)){
                best=5;done.clear();search(H,0);bin=best;
            }
            if(!counts[bin][0]){firstH[bin]=H;firstD[bin]=bad;}
            counts[bin][0]++;counts[bin][1]+=weight;
        }
        Mask a=H&-H,b=H+a;H=b|(((H^b)/a)>>2);
    }
    for(int i=0;i<7;i++)
        printf("bin=%d orbits=%lld labeled=%lld first_H=%u first_D=%u\n",
               i,counts[i][0],counts[i][1],firstH[i],firstD[i]);
}
''')
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "A C++ compiler is needed for this exhaustive pass."
subprocess.run([cc, "-O3", "-std=c++17", str(source), "-o", str(work/"heavy")],
               check=True)
print("Reusable solver:", work, flush=True)
print("Bins 0..4: smallest number of heavy decrements defeating the heavy-only test;"
      " 5: survives all <=4; 6: survives decrementing every heavy.", flush=True)
subprocess.run([str(work/"heavy"), "11"], check=True, timeout=270)
```

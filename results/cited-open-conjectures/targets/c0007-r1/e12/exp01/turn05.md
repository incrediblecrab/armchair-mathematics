```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil

# Test the large-s branches first. For EVERY degree-six vertex r, not just
# one member of the chosen K4, all red triangles in A=N_R(r) have total
# excess >=s-24, where excess(v)=d_B(v)-6. Enumerate global degree multisets
# and possible multisets of its six blue neighbours. All filters are necessary.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using H=array<int,19>;
int E,s,q,w[25],A[18],B[6],z;
long long counts[6],stars;
H hist,bestMin,bestMax;
int minBB,maxBB,maxCross;
map<pair<int,int>,int> ranges;

// Blue ordered AP6-free edge cap on any induced m-set.
int cap(int m){return m<=5?m*(m-1)/2:4*m-10;}

// n largest available weights in A-v, sorted. If any feasible T of size n
// exists, replacing its weights coordinatewise by larger available ones
// preserves every inequality tested here.
bool local(int n,int v){
    if(n>12 || n<0)return false;
    int x[18],k=0;
    for(int i=17;i>=0&&k<n;--i)if(i!=v)x[k++]=A[i];
    int t=q-A[v], arcs=0, demand=0, supply=0;
    for(int i=0;i<n;++i){
        int allowed=0;
        for(int j=0;j<n;++j)allowed+=i!=j && x[i]+x[j]>=t;
        int upper=min(5,allowed); // N_R^T(i) is a blue clique.
        if(upper<n-1-6-x[i])return false;
        arcs+=upper;
        if(2*x[i]<t)demand+=max(0,n-1-6-x[i]);
        else supply+=upper;
    }
    if(demand>supply || arcs<n*(n-1)-2*cap(n))return false;
    if(n>=6 && x[n-6]+x[n-5]<t)return false; // six lightest would be all blue
    int M=(n==12?12:n==11?11:n==10?9:0);
    // M red arcs with distinct sources and distinct targets in the double
    // cover. Even the M largest weights on each shore must admit a pairing.
    for(int i=0;i<M;++i)if(x[i]+x[M-1-i]<t)return false;
    return true;
}

void star(){
    H b{};int wb=0;for(int u:B){++b[u];wb+=u;}
    if(!b[0])return; // known adjacent degree-six property
    int k=0;
    for(int u=0;u<=18;++u)for(int j=0;j<hist[u]-b[u]-(u==0);++j)A[k++]=u;
    assert(k==18);
    // The total of the global blue degrees in A is 108+excess(A).
    // If e(A)=a then e(B)=E-6-sumdeg(A)+a.
    int sumA=108+(2*E-150)-wb;
    int lo=max(58,6+sumA-E),hi=min(E-29,6+sumA-E+cap(6));
    if(lo>hi)return;
    // Any subset on which the three largest weights sum to <q is
    // red-triangle-free; it has <=12 vertices by the enumerated catalogue.
    if(A[12]+A[11]+A[10]<q)return;
    int ming=0,maxg=0;
    for(int i=0;i<18;){
        int j=i+1;while(j<18&&A[j]==A[i])++j;
        // g is the internal blue degree of v in A, |T_v|=17-g.
        int g0=99,g1=-1;
        for(int g=5;g<=min(17,6+A[i]);++g)if(local(17-g,i)){
            g0=min(g0,g);g1=max(g1,g);
        }
        if(g1<0)return;
        ming+=(j-i)*g0;maxg+=(j-i)*g1;i=j;
    }
    lo=max(lo,(ming+1)/2);hi=min(hi,maxg/2);
    if(lo>hi)return;
    // Light subsets in A with all red triangles forbidden obey Mantel.
    // Charge their internal blue edges and global internal-degree minima
    // of the other vertices without counting an edge twice.
    for(int m=3;m<=18&&A[m-1]+A[m-2]+A[m-3]<q;++m){
        int inside=m*(m-1)/2-m*m/4, other=18-m;
        if(inside+max((5*other+1)/2,5*other-other*(other-1)/2)>hi)return;
    }
    ++stars;
    for(int i=0;i<=18;++i){bestMin[i]=min(bestMin[i],b[i]);bestMax[i]=max(bestMax[i],b[i]);}
    minBB=min(minBB,b[0]);maxBB=max(maxBB,b[0]);
    maxCross=max(maxCross,6-b[0]);
}

void chooseB(int pos,int from){
    if(pos==6){star();return;}
    for(int i=from;i<=25-(6-pos);++i){
        if(i>from&&w[i]==w[i-1])continue;
        B[pos]=w[i];chooseB(pos+1,i+1);
    }
}

void seq(){
    ++counts[0];hist.fill(0);for(int u:w)++hist[u];z=hist[0];
    // In a red clique of size p the number of common red neighbours is
    // at least 25-p-sum(d_B). For a low red triangle each such vertex
    // must supply the missing excess for a red K4. Consequently some
    // light initial segments are necessarily triangle-free.
    int pref=0;
    for(int i=0;i<25;++i){
        if(i<2)continue;
        int t=w[i]+w[i-1]+w[i-2];
        if(t>=q)break;
        int heavy=25-(lower_bound(w,w+25,q-t)-w);
        if(heavy<4-t && i+1>=13)return;
    }
    if(w[18]+w[17]+w[16]+w[15]<q)return; // ordered R(K4,AP6)=19
    ++counts[1];bestMin.fill(99);bestMax.fill(-1);
    minBB=99;maxBB=-1;maxCross=-1;
    chooseB(0,1);
    if(maxCross<0)return;
    ++counts[2];
    // All z vertices of weight zero must simultaneously have permitted
    // stars. Bound their blue incidences to each positive weight class.
    int other=25-z, needTotal=max(0,2*E-6*z-2*cap(other));
    int maxTotal=0,minTotal=0;
    for(int u=1;u<=18;++u)if(hist[u]){
        int need=hist[u]*max(0,6+u-(other-1));
        int avail=hist[u]*min(z,6+u);
        int lb=max(need,z*bestMin[u]),ub=min(avail,z*bestMax[u]);
        if(lb>ub)return;
        minTotal+=lb;maxTotal+=ub;
    }
    int crossLo=max({minTotal,needTotal,z*(6-maxBB),6*z-2*cap(z)});
    int crossHi=min(maxTotal,z*maxCross);
    if(crossLo%2)++crossLo; // 6*z minus twice an edge count
    if(crossLo>crossHi)return;
    ++counts[3];
    ++ranges[{z,w[24]}];
}
void gen(int i,int last,int left){
    if(i==25){if(!left)seq();return;}
    if(i==24){if(left>=last&&left<=18){w[i]=left;seq();}return;}
    for(int u=last;u<=min(18,left/(25-i));++u){w[i]=u;gen(i+1,u,left-u);}
}
int main(){
    for(E=89;E<=90;++E)for(s=29;s>=27;--s){
        q=s-24;fill(counts,counts+6,0);stars=0;ranges.clear();
        w[0]=0;gen(1,0,2*E-150);
        printf("E=%d s>=%d degree histograms: all=%lld clique-necessary=%lld feasible-r-star=%lld "
               "all-zero-star-incidence=%lld; retained individual star multisets=%lld\n",
               E,s,counts[0],counts[1],counts[2],counts[3],stars);
        printf("surviving histogram counts by number of degree-six vertices:");
        for(int i=0;i<=25;++i){int n=0;for(auto p:ranges)if(p.first.first==i)n+=p.second;
            if(n)printf(" %d:%d",i,n);}
        puts("");fflush(stdout);
    }
}
'''
with TemporaryDirectory(prefix="anchor_weight_") as tmp:
    p=Path(tmp)
    (p/"star.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","star.cpp","-o","star"],cwd=p,check=True)
    subprocess.run([str(p/"star")],cwd=p,check=True,timeout=275)
```

```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil

# Couple ALL degree-six roots. For a red pair of degree-six vertices,
# their two six-element blue neighbourhoods overlap in 0 or 1 vertex.
# The remaining 11 or 12 vertices T must admit a red-triangle-free
# colouring in which every red edge xy has w(x)+w(y)>=s-24.
# Enumerate the census of degree-six blue stars, not just individual
# permissible stars. For each weight g count red root pairs with their
# unique common blue neighbour of weight g. These counts have upper
# bounds from the paired star types and lower bounds from each vertex:
# its blue neighbours of degree six induce a union of cliques of size
# <=4 (a blue induced P3 would give its red endpoints TWO common blues).
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using H=array<int,19>;
using K=array<unsigned char,14>;
int E,Q,w[25],z,W,capN=50000;
H hist,bh;
unsigned R[5][12];
int pc(unsigned m){return __builtin_popcount(m);}
int cap(int n){return n<=5?n*(n-1)/2:4*n-10;}
int C2(int n){return n*(n-1)/2;}
int redmin(int n){return C2(n)-(n/4)*6-C2(n%4);}
bool assign12(int k,const int*x,int t,int i,unsigned used,int last,const int *req){
    if(i==12)return true;
    if(2*x[i]>=t){
        int a[12],n=0;
        for(int v=0;v<12;++v)if(!(used>>v&1))a[n++]=req[v];
        sort(a,a+n);
        for(int j=0;j<n;++j)if(a[j]>x[i+j])return false;
        return true;
    }
    for(int v=(i&&x[i]==x[i-1]?last+1:0);v<12;++v)if(!(used>>v&1)&&req[v]<=x[i]){
        int nr[12];copy(req,req+12,nr);
        for(unsigned p=R[k][v];p;p&=p-1)nr[__builtin_ctz(p)]=max(nr[__builtin_ctz(p)],t-x[i]);
        if(assign12(k,x,t,i+1,used|(1u<<v),v,nr))return true;
    }
    return false;
}
map<K,bool> cache;
bool Ttest(const int*x,int n,int t){
    if(n>12)return false;
    K key{};key[0]=n;key[1]=max(0,t);
    for(int j=0;j<n;++j)key[j+2]=min(6,x[j]);
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    bool ok=true;int arcs=0,dem=0,sup=0;
    for(int i=0;i<n;++i){
        int d=0;for(int j=0;j<n;++j)d+=i!=j&&x[i]+x[j]>=t;
        int ub=min(5,d),lb=max(0,n-7-x[i]);
        if(lb>ub)ok=false;
        arcs+=ub;if(2*x[i]<t)dem+=lb;else sup+=ub;
    }
    if(n>=6&&x[4]+x[5]<t)ok=false;
    if(arcs<n*(n-1)-2*cap(n)||dem>sup)ok=false;
    int m=n==12?12:n==11?11:n==10?9:0;
    for(int i=0;i<m;++i)if(x[n-m+i]+x[n-1-i]<t)ok=false;
    if(ok&&n==12){
        ok=false;
        for(int k=0;k<5&&!ok;++k){
            int req[12];for(int i=0;i<12;++i)req[i]=max(0,5-pc(R[k][i]));
            ok=assign12(k,x,t,0,0,-1,req);
        }
    }
    return cache[key]=ok;
}
vector<H> S;
void star(){
    if(!bh[0])return;
    int a[18],n=0,sw=0;
    for(int g=0;g<19;++g)for(int j=0;j<hist[g]-bh[g]-(g==0);++j){a[n++]=g;sw+=g;}
    assert(n==18);
    if(a[12]+a[11]+a[10]<Q)return;
    int lo=max(58,114+sw-E),hi=min(E-29,128+sw-E);
    if(lo>hi)return;
    int ml=0,mh=0,mins[18];
    for(int v=0;v<18;){
        int j=v+1;while(j<18&&a[j]==a[v])++j;
        int l=99,h=-1;
        for(int g=max(5,a[v]);g<=min(17,6+a[v]);++g){
            int k=17-g,x[12],p=k;
            for(int i=17;i>=0&&p;--i)if(i!=v)x[--p]=a[i];
            if(Ttest(x,k,Q-a[v])){l=min(l,g);h=max(h,g);}
        }
        if(l>h)return;
        for(int i=v;i<j;++i)mins[i]=l;
        ml+=l*(j-v);mh+=h*(j-v);v=j;
    }
    lo=max(lo,(ml+1)/2);hi=min(hi,mh/2);
    for(int n=3;n<=18&&a[n-1]+a[n-2]+a[n-3]<Q;++n){
        int rest=0;for(int i=n;i<18;++i)rest+=mins[i];
        lo=max(lo,(n==12?37:C2(n)-n*n/4)+max((rest+1)/2,rest-C2(18-n)));
    }
    if(lo<=hi)S.push_back(bh);
}
void genB(int i,int rem){
    if(!rem){star();return;}if(i==19)return;
    for(int j=0;j<=min(rem,hist[i]-(i==0));++j){bh[i]=j;genB(i+1,rem-j);}
    bh[i]=0;
}
struct Rel{bool blue=false;unsigned red=0;}; // bit 19: disjoint; bits 0..18: overlap weight
vector<vector<Rel>> rel;
vector<int> choice;
vector<pair<int,int>> active;
long long visits,stage[7],goodStars;
int colsum[19],calls;
bool exactCensus(){
    int bb=colsum[0];if(bb&1)return false;
    int cut=6*z-bb,m=25-z;
    if(bb>2*cap(z)||2*E-6*z-cut>2*cap(m))return false;
    int nred=C2(z)-bb/2, L[19]{},U[19]{},must[19]{},may[19]{};
    // For each weight class, distribute its blue incidences to the z
    // roots as evenly as possible. redmin(k) is NOT convex at multiples
    // of four, so use an exact scalar DP rather than Jensen's inequality.
    int totalmin=0,totalmax=0;
    for(int g=0;g<19;++g)if(hist[g]){
        if(!g){
            for(auto [i,k]:active){L[0]+=k*redmin(S[i][0]);U[0]+=k*C2(S[i][0]);}
        }else{
            int lo=max(0,6+g-(m-1)),hi=min(6+g,z),sum=colsum[g];
            if(sum<lo*hist[g]||sum>hi*hist[g])return false;
            vector<int> mn(sum+1,9999),mx(sum+1,-9999);mn[0]=mx[0]=0;
            for(int h=0;h<hist[g];++h){
                vector<int>a(sum+1,9999),b(sum+1,-9999);
                for(int s=0;s<=sum;++s)if(mx[s]>=0)
                    for(int j=lo;j<=hi&&s+j<=sum;++j){
                        a[s+j]=min(a[s+j],mn[s]+redmin(j));
                        b[s+j]=max(b[s+j],mx[s]+C2(j));
                    }
                mn.swap(a);mx.swap(b);
            }
            L[g]=mn[sum];U[g]=mx[sum];
        }
        totalmin+=L[g];totalmax+=U[g];
    }
    if(totalmin>nred)return false;
    int compulsoryRed=0,possibleRed=0,overlapMin=0,overlapMax=0;
    for(int p=0;p<(int)active.size();++p){
        auto [i,ni]=active[p];int needBlue=0,canBlue=0;
        for(int q=0;q<(int)active.size();++q){
            auto [j,nj]=active[q];auto r=rel[i][j];int count=nj-(i==j);
            if(!count)continue;
            if(!r.blue&&!r.red)return false;
            if(!r.red)needBlue+=count;if(r.blue)canBlue+=count;
            if(q>p)continue;
            int k=(i==j?C2(ni):ni*nj);
            if(!r.blue)compulsoryRed+=k;if(r.red)possibleRed+=k;
            if(!r.blue&&!(r.red>>19))overlapMin+=k;
            if(r.red&((1u<<19)-1))overlapMax+=k;
            for(int g=0;g<19;++g)if(r.red&(1u<<g)){
                may[g]+=k;if(!r.blue&&r.red==(1u<<g))must[g]+=k;
            }
        }
        if(needBlue>S[i][0]||canBlue<S[i][0])return false;
    }
    if(compulsoryRed>nred||possibleRed<nred)return false;
    int l=0,h=0;for(int g=0;g<19;++g){
        int a=max(L[g],must[g]),b=min(U[g],may[g]);if(a>b)return false;l+=a;h+=b;
    }
    return max(l,overlapMin)<=min({h,overlapMax,nred});
}
int census(int i,int rem){
    if(++visits>capN)return -1;
    if(!rem){++calls;return exactCensus();}
    if(i==(int)S.size())return 0;
    auto r=rel[i][i];int kmax=rem;
    if(!r.blue)kmax=min(kmax,z-S[i][0]);
    if(!r.red)kmax=min(kmax,1+S[i][0]);
    if(!r.blue&&!r.red)kmax=min(kmax,1);
    for(auto [j,k]:active)if(!rel[i][j].blue&&!rel[i][j].red)kmax=0;
    for(int k=kmax;k>=0;--k){
        if(k){active.emplace_back(i,k);for(int g=0;g<19;++g)colsum[g]+=k*S[i][g];}
        int ans=census(i+1,rem-k);
        if(k){active.pop_back();for(int g=0;g<19;++g)colsum[g]-=k*S[i][g];}
        if(ans)return ans;
    }
    return 0;
}
void seq(){
    ++stage[0];hist.fill(0);for(int u:w)++hist[u];z=hist[0];
    for(int i=2;i<25;++i){
        int t=w[i]+w[i-1]+w[i-2];if(t>=Q)break;
        int heavy=25-(lower_bound(w,w+25,Q-t)-w);
        if(i>=12&&heavy<4-t)return;
    }
    if(w[18]+w[17]+w[16]+w[15]<Q)return;
    ++stage[1];S.clear();bh.fill(0);genB(0,6);if(S.empty())return;
    ++stage[2];
    int n=S.size();rel.assign(n,vector<Rel>(n));
    for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
        auto &r=rel[i][j];r.blue=S[i][0]&&S[j][0];
        for(int ov=0;ov<=19;++ov){
            if(ov<19&&(!S[i][ov]||!S[j][ov]))continue;
            int x[12],k=0;bool ok=true;
            for(int g=0;g<19;++g){
                int rem=hist[g]-2*(g==0)-S[i][g]-S[j][g]+(g==ov);
                if(rem<0){ok=false;break;}
                for(int l=0;l<rem;++l){if(k==12){ok=false;break;}x[k++]=g;}
                if(!ok)break;
            }
            if(ok&&Ttest(x,k,Q))r.red|=1u<<ov;
        }
        rel[j][i]=r;
    }
    // Any star demanding a red zero neighbour needs some compatible
    // star type, including possibly its own type.
    vector<int> keep;
    for(int i=0;i<n;++i)if(S[i][0]==z-1||any_of(rel[i].begin(),rel[i].end(),[](Rel r){return r.red!=0;}))keep.push_back(i);
    if(keep.empty())return;
    vector<H> ss;vector<vector<Rel>> rr;
    for(int i:keep){ss.push_back(S[i]);rr.emplace_back();for(int j:keep)rr.back().push_back(rel[i][j]);}
    S.swap(ss);rel.swap(rr);++stage[3];goodStars+=S.size();
    visits=0;calls=0;active.clear();fill(colsum,colsum+19,0);
    int ok=census(0,z);
    if(ok<0){++stage[4];return;}
    if(ok){++stage[5];printf("H %d %d",E,Q+24);for(int v:hist)printf(" %d",v);puts("");}
}
void gen(int i,int last,int left){
    if(i==24){if(left>=last&&left<=18){w[i]=left;seq();}return;}
    for(int k=last;k<=min(18,left/(25-i));++k){w[i]=k;gen(i+1,k,left-k);}
}
int main(int argc,char**argv){
    const char* m[]={"55295ebb415c780","55295ebbc11c780","55295ebbc15c780","5aa8aaafc156780","115295ebba15c680"};
    for(int k=0;k<5;++k){
        auto red=strtoull(m[k],nullptr,16);
        for(int i=0,p=0;i<12;++i)for(int j=i+1;j<12;++j,++p)if(p<64&&(red>>p&1)){
            R[k][i]|=1u<<j;R[k][j]|=1u<<i;}
    }
    E=atoi(argv[1]);Q=atoi(argv[2])-24;capN=atoi(argv[3]);
    w[0]=0;gen(1,0,2*E-150);
    printf("S %d %d",E,Q+24);for(int i=0;i<6;++i)printf(" %lld",stage[i]);printf(" %lld\n",goodStars);
}
'''
with TemporaryDirectory(prefix="min_anchor_pair_census_") as tmp:
    p=Path(tmp);(p/"pair.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","pair.cpp","-o","pair"],cwd=p,check=True)
    from time import monotonic
    start=monotonic()
    for E,s,cap,seconds in [(89,29,10000,8),(90,29,20000,14),(89,28,4000,65),
                            (90,28,2500,100),(89,27,120,50),(90,27,80,40)]:
        left=265-(monotonic()-start)
        if left<1:break
        try:
            rows=subprocess.check_output([str(p/"pair"),str(E),str(s),str(cap)],cwd=p,text=True,
                                         timeout=min(left,seconds)).splitlines()
        except subprocess.TimeoutExpired:
            print("Incomplete histogram sweep",E,s,flush=True);continue
        H=[list(map(int,l.split()[3:])) for l in rows if l.startswith("H ")]
        print("E,s>=,all histograms,clique-pass,star-pass,paired-star-pass,census UNKNOWN,census pass,paired star types:",
              rows[-1][2:],flush=True)
        print("Census passes by number of degree-six vertices:",sorted(Counter(h[0] for h in H).items()),flush=True)
        if s==28 and E==89:
            for h in H:print("retained",[(6+i,n) for i,n in enumerate(h) if n],flush=True)
```

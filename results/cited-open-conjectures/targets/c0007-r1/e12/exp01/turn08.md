```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Test s>=28 without assuming a 12-set exists. For a degree-six root r,
# enumerate possible blue-neighbour degree profiles for EVERY vertex in
# A=N_R(r), requiring reciprocal incidences inside A. Refine each profile
# by splitting A-v into its proposed blue and red neighbourhoods.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using H=array<int,19>;
using L=array<unsigned char,19>;
int E,Q,w[25],W[18],lo,hi,K;
H hist,bh,ah,wt,mn,mx;
unsigned R[5][12];
long long stages[6],stars[4];
int cap(int n){return n<=5?n*(n-1)/2:4*n-10;}
int pc(unsigned m){return __builtin_popcount(m);}
int triFloor(int n){return n*(n-1)/2-n*n/4;}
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
map<array<unsigned char,14>,bool> cacheT;
bool Ttest(const L&c,int v,int n){
    if(n>12)return false;
    int x[12],h=0,t=max(0,Q-wt[v]);
    for(int i=0;i<K;++i)for(int j=0;j<c[i];++j)x[h++]=min(6,wt[i]);
    assert(h==n);
    array<unsigned char,14> key{};key[0]=n;key[1]=t;copy(x,x+n,key.begin()+2);
    auto it=cacheT.find(key);if(it!=cacheT.end())return it->second;
    bool ok=true;int arcs=0,dem=0,sup=0;
    for(int i=0;i<n;++i){
        int d=0;for(int j=0;j<n;++j)d+=i!=j&&x[i]+x[j]>=t;
        int ub=min(5,d),lb=max(0,n-7-x[i]);
        if(lb>ub)ok=false;
        arcs+=ub;if(2*x[i]<t)dem+=lb;else sup+=ub;
    }
    if(n>=6&&x[4]+x[5]<t)ok=false;
    if(arcs<n*(n-1)-2*cap(n)||dem>sup)ok=false;
    int M=n==12?12:n==11?11:n==10?9:0;
    for(int i=0;i<M;++i)if(x[n-M+i]+x[n-1-i]<t)ok=false;
    if(n==12&&ok){
        ok=false;
        for(int k=0;k<5&&!ok;++k){
            int req[12];for(int i=0;i<12;++i)req[i]=max(0,5-pc(R[k][i]));
            ok=assign12(k,x,t,0,0,-1,req);
        }
    }
    return cacheT[key]=ok;
}

struct Opt{L b{},t{};int g=0;bool live=true;};
vector<Opt> dom[19];
void create(int v,int i,int g,Opt &p){
    if(g>6+wt[v])return;
    if(i==K){
        if(g<max(5,wt[v])||!Ttest(p.t,v,17-g))return;
        p.g=g;dom[v].push_back(p);return;
    }
    int avail=ah[i]-(i==v);
    for(int k=0;k<=avail&&g+k<=6+wt[v];++k){
        p.b[i]=k;p.t[i]=avail-k;create(v,i+1,g+k,p);
    }
}
// For a fixed v and its profile p, every other u must admit a live
// profile. If uv is red, then within T=N_R^A(v) the red neighbours of
// u are independent in red (size <=5) and have weights >=Q-w(v)-w(u).
// Track extrema of the degree into T and into B separately on both
// sides of the cut. Only delete an option on a necessary condition.
bool support(int v,const Opt&p){
    int n=17-p.g,B=p.g;
    int minTT=0,maxTT=0,minBB=0,maxBB=0,minTB=0,maxTB=0,minBT=0,maxBT=0;
    for(int u=0;u<K;++u)for(int side=0;side<2;++side){
        bool inB=side;int count=inB?p.b[u]:p.t[u];
        if(!count)continue;
        int lt=99,ht=-1,lb=99,hb=-1;
        for(const auto&d:dom[u])if(d.live){
            int lowT=0,highT=0;bool ok=true;
            for(int j=0;j<K;++j){
                int nb=d.b[j]-(inB&&j==v);
                if(nb<0 || (!inB&&j==v&&d.t[j]==0)){ok=false;break;}
                int availT=p.t[j]-(!inB&&u==j),availB=p.b[j]-(inB&&u==j);
                int l=max(0,nb-availB),h=min(nb,availT);
                if(!inB&&wt[v]+wt[u]+wt[j]<Q)l=max(l,availT);
                if(l>h){ok=false;break;}
                lowT+=l;highT+=h;
            }
            if(!ok)continue;
            if(!inB)lowT=max(lowT,n-6);
            if(lowT>highT)continue;
            int rem=d.g-inB;
            lt=min(lt,lowT);ht=max(ht,highT);
            lb=min(lb,rem-highT);hb=max(hb,rem-lowT);
        }
        if(ht<0)return false;
        if(inB){
            minBT+=count*lt;maxBT+=count*ht;
            minBB+=count*lb;maxBB+=count*hb;
        }else{
            minTT+=count*lt;maxTT+=count*ht;
            minTB+=count*lb;maxTB+=count*hb;
        }
    }
    int tl=max((minTT+1)/2,n==12?37:triFloor(n)),th=min(maxTT/2,cap(n));
    int bl=(minBB+1)/2,bh=min(maxBB/2,cap(B));
    int cl=max(minTB,minBT),ch=min(maxTB,maxBT);
    return tl<=th&&bl<=bh&&cl<=ch&&p.g+tl+bl+cl<=hi&&p.g+th+bh+ch>=lo;
}
int Atest(){
    for(int v=0;v<K;++v){
        dom[v].clear();Opt p;create(v,0,0,p);
        if(dom[v].empty())return 0;
    }
    bool changed=true;
    while(changed){
        changed=false;
        for(int v=0;v<K;++v){
            int alive=0;
            for(auto &p:dom[v])if(p.live){
                if(support(v,p))++alive;else {p.live=false;changed=true;}
            }
            if(!alive)return 1;
        }
        int emin=0,emax=0,gmin=0,gmax=0,lower[19][19],upper[19][19];
        for(int v=0;v<K;++v){
            int x=99,y=0;
            for(int u=0;u<K;++u){lower[v][u]=99;upper[v][u]=0;}
            for(const auto&p:dom[v])if(p.live){
                x=min(x,p.g);y=max(y,p.g);
                for(int u=0;u<K;++u){
                    lower[v][u]=min(lower[v][u],int(p.b[u]));
                    upper[v][u]=max(upper[v][u],int(p.b[u]));
                }
            }
            gmin+=ah[v]*x;gmax+=ah[v]*y;
        }
        for(int v=0;v<K;++v)for(int u=v;u<K;++u){
            int l=max(ah[u]*lower[u][v],ah[v]*lower[v][u]);
            int h=min(ah[u]*upper[u][v],ah[v]*upper[v][u]);
            if(u==v){l=(l+1)/2;h/=2;}
            if(l>h)return 1;
            emin+=l;emax+=h;
        }
        lo=max({lo,emin,(gmin+1)/2});hi=min({hi,emax,gmax/2});
        if(lo>hi)return 1;
        for(int v=0;v<K;++v)for(auto&p:dom[v])if(p.live){
            for(int u=0;u<K;++u)if(u!=v){
                int l=p.b[u]+(ah[v]-1)*lower[v][u],h=p.b[u]+(ah[v]-1)*upper[v][u];
                if(l>ah[u]*upper[u][v]||h<ah[u]*lower[u][v]){
                    p.live=false;changed=true;break;
                }
            }
        }
        for(int v=0;v<K;++v)if(none_of(dom[v].begin(),dom[v].end(),[](const Opt&p){return p.live;}))return 1;
    }
    return 2;
}

void star(){
    if(!bh[0])return;
    int sum=0,k=0;K=0;
    for(int i=0;i<=18;++i){
        int h=hist[i]-bh[i]-(i==0);
        if(h){wt[K]=i;ah[K++]=h;sum+=(6+i)*h;for(int j=0;j<h;++j)W[k++]=i;}
    }
    assert(k==18);
    lo=max(58,6+sum-E);hi=min(E-29,6+sum-E+cap(6));
    if(lo>hi||W[12]+W[11]+W[10]<Q)return;
    for(int m=3;m<=18&&W[m-1]+W[m-2]+W[m-3]<Q;++m){
        int other=18-m,inf=m==12?37:triFloor(m);
        lo=max(lo,inf+max((5*other+1)/2,5*other-other*(other-1)/2));
    }
    if(lo>hi)return;
    ++stars[0];
    int result=Atest();
    if(result<1)return;
    ++stars[1];
    if(result<2)return;
    ++stars[2];
    for(int i=0;i<19;++i){mn[i]=min(mn[i],bh[i]);mx[i]=max(mx[i],bh[i]);}
}
void pick(int i,int rem){
    if(!rem){star();return;}
    if(i>=19)return;
    for(int k=0;k<=min(rem,hist[i]-(i==0));++k){bh[i]=k;pick(i+1,rem-k);}
    bh[i]=0;
}
void seq(){
    ++stages[0];hist.fill(0);for(int u:w)++hist[u];
    for(int i=2;i<25;++i){
        int t=w[i]+w[i-1]+w[i-2];if(t>=Q)break;
        int heavy=25-(lower_bound(w,w+25,Q-t)-w);
        if(heavy<4-t&&i>=12)return;
    }
    if(w[18]+w[17]+w[16]+w[15]<Q)return;
    ++stages[1];
    mn.fill(99);mx.fill(-1);bh.fill(0);
    long long before=stars[1];pick(0,6);if(stars[1]>before)++stages[2];
    if(mx[0]<0)return;
    ++stages[3];
    int z=hist[0],other=25-z,low=0,high=0;
    for(int i=1;i<=18;++i)if(hist[i]){
        int l=max(hist[i]*max(0,6+i-(other-1)),z*mn[i]);
        int h=min(hist[i]*min(z,6+i),z*mx[i]);
        if(l>h)return;low+=l;high+=h;
    }
    low=max({low,2*E-6*z-2*cap(other),6*z-2*cap(z),z*(6-mx[0])});
    high=min(high,z*(6-mn[0]));if(low%2)++low;
    if(low>high)return;
    ++stages[4];++stages[5+0]*(0); // stages[5] unused
    if(stages[4]<=8){printf(" witness histogram E=%d s>=%d:",E,Q+24);
        for(int i=0;i<=18;++i)if(hist[i])printf(" %d^%d",6+i,hist[i]);puts("");}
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
            R[k][i]|=1u<<j;R[k][j]|=1u<<i;
        }
    }
    E=atoi(argv[1]);Q=atoi(argv[2])-24;
    w[0]=0;gen(1,0,2*E-150);
    printf("E=%d s>=%d histogram counts: all=%lld clique-necessary=%lld local-domains=%lld "
           "mutually-supported=%lld zero-class-incidences=%lld; degree-six star counts: "
           "preliminary=%lld local-domains=%lld mutually-supported=%lld\n",
           E,Q+24,stages[0],stages[1],stages[2],stages[3],stages[4],stars[0],stars[1],stars[2]);
}
'''
cpp=cpp.replace("++stages[4];++stages[5+0]*(0); // stages[5] unused","++stages[4];")
with TemporaryDirectory(prefix="anchor_reciprocity_") as tmp:
    p=Path(tmp)
    (p/"local.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","local.cpp","-o","local"],cwd=p,check=True)
    from time import monotonic
    start=monotonic()
    for s,E in ((29,90),(28,89),(28,90),(27,89),(27,90)):
        left=int(265-(monotonic()-start))
        if left<2:break
        try:
            subprocess.run([str(p/"local"),str(E),str(s)],cwd=p,timeout=min(left,95),check=True)
        except subprocess.TimeoutExpired:
            print("Incomplete, no exclusion inferred:",E,s,flush=True)
```

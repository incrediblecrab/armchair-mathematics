```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict
from itertools import combinations
import subprocess, shutil

# For s>=29 test every degree class as the distinguished vertex r, not
# only degree-six r. All tests are necessary; the maximum available
# weights used in a common red neighbourhood are a relaxation.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using H=array<int,19>;
int E,W[25],B[25],A[25],r,na,dr;
H hist,bh,mn[19],mx[19];
long long stages[6];
int cap(int n){return n<=5?n*(n-1)/2:4*n-10;}
unsigned G[5][12];
int pc(unsigned x){return __builtin_popcount(x);}
int minwt(int k,int i){return max(0,5-pc(G[k][i]));}

bool assign12(int k,const int *x,int t,int i,unsigned used,int last,int *req){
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
        for(unsigned p=G[k][v];p;p&=p-1){
            int u=__builtin_ctz(p);nr[u]=max(nr[u],t-x[i]);
        }
        if(assign12(k,x,t,i+1,used|(1u<<v),v,nr))return true;
    }
    return false;
}
map<array<int,14>,bool> cache;
bool Ttest(int n,int v){
    if(n>12)return false;
    int x[12],j=n;
    for(int i=na-1;i>=0&&j;--i)if(i!=v)x[--j]=min(6,A[i]);
    int t=max(0,5-r-A[v]); // r is the root's excess, not its degree
    array<int,14> key{};key[0]=n;key[1]=t;copy(x,x+n,key.begin()+2);
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    bool ok=true;
    int arcs=0,dem=0,sup=0;
    for(int i=0;i<n;++i){
        int allowed=0;for(int j=0;j<n;++j)allowed+=i!=j&&x[i]+x[j]>=t;
        int ub=min(5,allowed),lb=max(0,n-7-x[i]);
        if(lb>ub)ok=false;
        arcs+=ub;if(2*x[i]<t)dem+=lb;else sup+=ub;
    }
    if(n>=6&&x[4]+x[5]<t)ok=false;
    if(arcs<n*(n-1)-2*cap(n)||dem>sup)ok=false;
    int M=n==12?12:n==11?11:n==10?9:0;
    for(int i=0;i<M;++i)if(x[n-M+i]+x[n-1-i]<t)ok=false;
    if(ok&&n==12){
        ok=false;
        for(int k=0;k<5&&!ok;++k){
            int req[12];for(int i=0;i<12;++i)req[i]=minwt(k,i);
            ok=assign12(k,x,t,0,0,-1,req);
        }
    }
    return cache[key]=ok;
}

vector<H> options[19];
void star(){
    if(!r&&!bh[0])return;
    int k=0,sum=0;
    for(int i=0;i<19;++i)for(int j=0;j<hist[i]-bh[i]-(r==i);++j){
        A[k++]=i;sum+=6+i;
    }
    assert(k==na);
    if(na>=13 && A[12]+A[11]+A[10]<5-r)return;
    // A is red-K4-free; T=N_R(r,v) is red-triangle-free.
    int n=na,L=n/3,b=n%3;
    int lo=b*L*(L+1)/2+(3-b)*L*(L-1)/2;
    if(n==18)lo=max(lo,58);
    lo=max(lo,dr+sum-E);
    int hi=min({cap(n),dr+sum-E+cap(dr),sum/2});
    if(n==18)hi=min(hi,E-29);
    if(lo>hi)return;
    int gmin[25],gmax[25],glo=0,ghi=0;
    for(int i=0;i<n;){
        int h=i+1;while(h<n&&A[h]==A[i])++h;
        int mn=99,mx=-1;
        for(int g=max({0,n-13,6+A[i]-dr});g<=min(n-1,6+A[i]);++g)
            if(Ttest(n-1-g,i)){mn=min(mn,g);mx=max(mx,g);}
        if(mx<0)return;
        for(int j=i;j<h;++j){gmin[j]=mn;gmax[j]=mx;}
        glo+=(h-i)*mn;ghi+=(h-i)*mx;i=h;
    }
    lo=max(lo,(glo+1)/2);hi=min(hi,ghi/2);
    // For every light triangle-free prefix, combine its internal edge
    // floor with the actual internal degree requirements of the others.
    for(int m=3;m<=n&&A[m-1]+A[m-2]+A[m-3]<5-r;++m){
        int floor=m*(m-1)/2-m*m/4,other=0;
        if(m==12)floor=max(floor,37);
        for(int j=m;j<n;++j)other+=gmin[j];
        lo=max(lo,floor+max((other+1)/2,other-(n-m)*(n-m-1)/2));
    }
    if(lo>hi)return;
    for(int i=0;i<19;++i){mn[r][i]=min(mn[r][i],bh[i]);mx[r][i]=max(mx[r][i],bh[i]);}
    options[r].push_back(bh);
}
void genB(int i,int rem){
    if(!rem){star();return;}
    if(i==19)return;
    int avail=hist[i]-(i==r);
    for(int k=0;k<=min(rem,avail);++k){bh[i]=k;genB(i+1,rem-k);}
    bh[i]=0;
}
void seq(){
    ++stages[0];hist.fill(0);for(int u:W)++hist[u];
    for(int i=2;i<25;++i){
        int t=W[i]+W[i-1]+W[i-2];if(t>=5)break;
        int heavy=25-(lower_bound(W,W+25,5-t)-W);
        if(heavy<4-t&&i>=12)return;
    }
    if(W[18]+W[17]+W[16]+W[15]<5)return;
    ++stages[1];
    for(r=0;r<19;++r)if(hist[r]){
        dr=6+r;na=24-dr;options[r].clear();bh.fill(0);mn[r].fill(99);mx[r].fill(-1);
        genB(0,dr);if(options[r].empty())return;
        if(r==0)++stages[2];
    }
    ++stages[3];
    for(int i=0;i<19;++i)if(hist[i]){
        int low=0,high=0,z=hist[i],other=25-z;
        for(int j=0;j<19;++j)if(hist[j]&&i!=j){
            int l=max(z*mn[i][j],hist[j]*mn[j][i]),h=min(z*mx[i][j],hist[j]*mx[j][i]);
            if(l>h)return;
            low+=l;high+=h;
        }
        int total=z*(6+i),outer=2*E-total;
        low=max({low,total-z*mx[i][i],total-2*cap(z),outer-2*cap(other)});
        high=min(high,total-z*mn[i][i]);
        if((low&1)!=(total&1))++low;
        if(low>high)return;
    }
    ++stages[4];
    printf("H %d",E);for(int j=0;j<19;++j)printf(" %d",hist[j]);puts("");
    for(int j=0;j<19;++j)if(hist[j]){
        for(auto opt:options[j]){
            printf("B %d",j);for(int i=0;i<19;++i)if(hist[i])printf(" %d",opt[i]);puts("");
        }
    }
}
void gen(int i,int last,int left){
    if(i==24){if(left>=last&&left<=18){W[i]=left;seq();}return;}
    for(int k=last;k<=min(18,left/(25-i));++k){W[i]=k;gen(i+1,k,left-k);}
}
int main(){
    // Lexicographic red masks; write top two bits independently of uint64_t.
    const char* masks[]={"55295ebb415c780","55295ebbc11c780","55295ebbc15c780","5aa8aaafc156780","115295ebba15c680"};
    for(int k=0;k<5;++k){
        unsigned long long m=strtoull(masks[k],nullptr,16);
        for(int i=0,p=0;i<12;++i)for(int j=i+1;j<12;++j,++p)if(p<64&&(m>>p&1)){
            G[k][i]|=1u<<j;G[k][j]|=1u<<i;
        }
    }
    for(E=89;E<=90;++E){
        fill(stages,stages+6,0);W[0]=0;gen(1,0,2*E-150);
        printf("S %d",E);for(int i=0;i<5;++i)printf(" %lld",stages[i]);puts("");
    }
}
'''
with TemporaryDirectory(prefix="all_root_stars_") as tmp:
    p=Path(tmp)
    (p/"stars.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","stars.cpp","-o","stars"],cwd=p,check=True)
    lines=subprocess.check_output([str(p/"stars")],cwd=p,text=True,timeout=210).splitlines()

from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
cases=[]
for l in lines:
    tag,*z=l.split()
    z=list(map(int,z))
    if tag=="S":
        print("E, degree histograms, clique filter, degree-six star, every degree class has a star, reciprocal incidence:",*z,flush=True)
    elif tag=="H":
        E,*hist=z
        opts=defaultdict(list)
        classes=[i for i,n in enumerate(hist) if n]
        cases.append((E,hist,classes,opts))
    else:
        r,*counts=z
        opts[r].append(counts)

# Exact joint star consistency on one simple blue graph: choose one of the
# computed neighbour profiles for every vertex and use the same edge bits
# in both endpoint constraints. All low-sum red K4s and all red K5s are
# forbidden. This last screen relaxes global order and never treats UNKNOWN
# as an exclusion.
from time import monotonic
start=monotonic()
for E,hist,classes,opts in cases:
    W=[i for i in classes for _ in range(hist[i])]
    V=range(25)
    pool=IDPool()
    ed={p:pool.id(p) for p in combinations(V,2)}
    C=[]
    for u in V:
        alts=[pool.id(("star",u,j)) for j in range(len(opts[W[u]]))]
        C.append(alts)
        for j,g in enumerate(classes):
            ls=[ed[min(u,v),max(u,v)] for v in V if v!=u and W[v]==g]
            for k in sorted({p[j] for p in opts[W[u]]}):
                if not ls:
                    assert k==0
                    continue
                tag=pool.id(("count",u,j,k))
                for a,p in zip(alts,opts[W[u]]):
                    if p[j]==k:C.append([-a,tag])
                eq=CardEnc.equals(ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses
                C.extend([[-tag]+c for c in eq])
    C.extend([ed[p] for p in combinations(t,2)] for t in combinations(V,4) if sum(W[u] for u in t)<5)
    C.extend([ed[p] for p in combinations(t,2)] for t in combinations(V,5))
    # Pin a degree-six star up to degree-preserving renaming. Test all its options.
    group=[[v for v in V if v and W[v]==g] for g in classes]
    outcomes=Counter()
    for profile in opts[0]:
        blue={v for g,k in zip(group,profile) for v in g[:k]}
        units=[[ed[0,v] if v in blue else -ed[0,v]] for v in range(1,25)]
        if monotonic()-start>55:
            outcomes["unattempted"]+=1
            continue
        with Solver(name="cadical195",bootstrap_with=C+units) as sat:
            sat.conf_budget(2500)
            ans=sat.solve_limited()
            outcomes[str(ans)]+=1
    print("s>=29 E, positive degree multiplicities (degree,count), legal star counts by degree, pinned graph tests:",
          E,[(6+i,hist[i]) for i in classes],[len(opts[i]) for i in classes],dict(outcomes),flush=True)
```

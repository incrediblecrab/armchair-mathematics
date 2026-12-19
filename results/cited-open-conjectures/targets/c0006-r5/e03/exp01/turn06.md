```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Let uv be a red edge with both degrees 10. Such an edge exists: at least
# 15 vertices have degree 10, and an independent set has size at most 10.
# A=N(u), B=N(v) are disjoint independent 10-sets; X has just five vertices.
# In a maximal triangle-free graph a in A and b in B are adjacent exactly
# when their X-neighbourhood masks are disjoint. Thus (X,A-masks,B-masks)
# reconstructs the whole graph. Both lists have a distinguished zero mask.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using C=chrono::steady_clock;
using U=unsigned;
using V=vector<int>;
using P=array<int,5>;
C::time_point deadline;
int pc(int m){return __builtin_popcount(m);}
int xg[5],dx[5],wt[32],xn[32],eX,xtag;
int A[10]={},B[10]={},aX[5],bX[5],cost[32],hit[32],aa,lo,hi;
bool ind[32],stop=false;
vector<array<int,32>> perms;
long long visits=0, profiles=0, leaves=0, valid=0;
long long byedges[126]={};
map<vector<int>,vector<vector<U>>> reps;
int nrep=0;
bool expired(){
    if((++visits&65535)==0 && C::now()>deadline)stop=true;
    return stop;
}
struct QG{vector<U> r;V w;};
QG quotient(array<U,25> g){
    QG q;V a;
    for(int i=0;i<25;i++){
        int k=0;
        while(k<(int)a.size() && g[a[k]]!=g[i])k++;
        if(k==(int)a.size()){a.push_back(i);q.w.push_back(0);}
        q.w[k]++;
    }
    for(int i:a){
        U r=0;
        for(int j=0;j<(int)a.size();j++)if(g[i]>>a[j]&1u)r|=1u<<j;
        q.r.push_back(r);
    }
    return q;
}
bool iso(const vector<U>& old,const QG& q,const V& order,int k,V& f,U used){
    if(k==(int)order.size())return true;
    int i=order[k],n=q.r.size();
    for(int j=0;j<n;j++){
        if((used>>j&1) || (int)(old[n+j])!=q.w[i] || pc(old[j])!=pc(q.r[i]))continue;
        bool ok=true;
        for(int h=0;h<k;h++){
            int t=order[h];
            if(((old[j]>>f[t])&1)!=((q.r[i]>>t)&1)){ok=false;break;}
        }
        if(ok){f[i]=j;if(iso(old,q,order,k+1,f,used|(1u<<j)))return true;}
    }
    return false;
}
void save(const array<U,25>& g,int ne){
    QG q=quotient(g);int n=q.w.size();V key={n,ne},seq(n);
    for(int i=0;i<n;i++)seq[i]=1000*q.w[i]+pc(q.r[i]);
    sort(seq.begin(),seq.end());key.insert(key.end(),seq.begin(),seq.end());
    V order(n),f(n);iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[&](int a,int b){
        return count(seq.begin(),seq.end(),1000*q.w[a]+pc(q.r[a]))<
               count(seq.begin(),seq.end(),1000*q.w[b]+pc(q.r[b]));
    });
    for(auto &old:reps[key])if(iso(old,q,order,0,f,0))return;
    vector<U> entry=q.r;for(int w:q.w)entry.push_back(w);
    reps[key].push_back(entry);nrep++;
    if(nrep<=100){
        printf("family %d edges %d weights",nrep,ne);for(int w:q.w)printf(" %d",w);
        printf(" quotient");for(auto r:q.r)printf(" %x",r);
        printf("\n");fflush(stdout);
    }
}
bool independent11(const array<U,25>& g,U vs,int need){
    if(need<=0)return true;
    while(pc(vs)>=need){
        U bit=vs&-vs;vs-=bit;
        if(independent11(g,vs&~g[__builtin_ctz(bit)],need-1))return true;
    }
    return false;
}
void finish(int b,int cb){
    leaves++;
    if(b<aa)return;
    for(int x=0;x<5;x++)if(!bX[x])return;
    int ne=100+aa+eX-cb;
    if(ne<120)return;
    array<U,25> g={};
    auto link=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<10;i++){
        for(int j=0;j<10;j++)if(!(A[i]&B[j]))link(i,10+j);
        for(int j=0;j<5;j++){
            if(A[i]>>j&1)link(i,20+j);
            if(B[i]>>j&1)link(10+i,20+j);
        }
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(xg[i]>>j&1)link(20+i,20+j);
    U high=0;
    for(int i=0;i<25;i++){
        if(pc(g[i])>10)return;
        if(pc(g[i])==10)high|=1u<<i;
        for(int j=0;j<i;j++){
            bool linked=g[i]>>j&1;
            if(linked==(bool)(g[i]&g[j]))return;
        }
    }
    if(independent11(g,(1u<<25)-1,11))return;
    valid++;byedges[ne]++;
    // Any red 5-cycle on degree-10 vertices meets every vertex twice:
    // sum of its degrees is 50, and each vertex meets it at most twice.
    // The five possible neighbour pairs give a C5 homomorphism. All such
    // graphs were excluded for every order in turn 5.
    for(int a=0;a<25;a++)if(high>>a&1)
      for(int b1=a+1;b1<25;b1++)if((high&g[a])>>b1&1)
        for(int c=a+1;c<25;c++)if((high&g[b1])>>c&1)
          for(int d=a+1;d<25;d++)if(d!=b1 && ((high&g[c])>>d&1))
            if((high&g[d]&g[a])&~((1u<<(b1+1))-1))return;
    save(g,ne);
}
void enumB(const V& opt,int at,int k,int b,int cb){
    if(expired())return;
    if(k==10){finish(b,cb);return;}
    if(at==(int)opt.size() || b+(10-k)*wt[opt[at]]<aa)return;
    int t=opt[at],lim=10-k;
    if(cost[t])lim=min(lim,(aa+eX-20-cb)/cost[t]);
    for(int x=0;x<5;x++)if(t>>x&1)lim=min(lim,10-dx[x]-aX[x]-bX[x]);
    if(t==0){
        fill(B+k,B+10,0);
        finish(b,cb);
        return;
    }
    for(int cnt=0;cnt<=lim && !stop;cnt++){
        enumB(opt,at+1,k+cnt,b+cnt*wt[t],cb+cnt*cost[t]);
        if(cnt<lim){
            B[k+cnt]=t;
            for(int x=0;x<5;x++)if(t>>x&1)bX[x]++;
        }
    }
    for(int x=0;x<5;x++)if(t>>x&1)bX[x]-=lim;
}
void profile(int a){
    profiles++;aa=a;
    V opt;
    for(int t=0;t<32;t++){
        int h=0,can=0;
        for(int s:A){if(s&t)h++;else can|=s;}
        hit[t]=h;cost[t]=h-wt[t];
        if(!ind[t])continue;
        if(cost[t]<0)return; // t plus the A-vertices it misses is independent.
        if(cost[t]<=aa+eX-20 && (can|xn[t]|t)==31)opt.push_back(t);
    }
    for(int s:A){
        int can=0;
        for(int t:opt)if(!(s&t))can|=t;
        if((s|xn[s]|can)!=31)return;
    }
    sort(opt.begin(),opt.end(),[](int t,int u){return wt[t]>wt[u];});
    fill(bX,bX+5,0);
    enumB(opt,0,1,0,0);
}
void enumA(int last,int k,int a,const V& stabilizer){
    if(expired() || a>hi || a+5*(10-k)<lo)return;
    if(a>=lo){
        bool cover=true;
        for(int x=0;x<5;x++)if(!aX[x])cover=false;
        if(cover){fill(A+k,A+10,0);profile(a);}
    }
    if(k==10 || a==hi)return;
    for(int t=last-1;t>=1 && !stop;t--){
        if(!ind[t] || a+wt[t]>hi)continue;
        V stab;bool canon=true;
        for(int j:stabilizer){
            int s=perms[j][t];
            if(s>t){canon=false;break;}
            if(s==t)stab.push_back(j);
        }
        if(!canon)continue;
        int lim=min(10-k,(hi-a)/wt[t]);
        for(int x=0;x<5;x++)if(t>>x&1)lim=min(lim,9-dx[x]-aX[x]);
        for(int cnt=1;cnt<=lim;cnt++){
            A[k+cnt-1]=t;
            for(int x=0;x<5;x++)if(t>>x&1)aX[x]++;
            enumA(t,k+cnt,a+cnt*wt[t],stab);
        }
        for(int x=0;x<5;x++)if(t>>x&1)aX[x]-=lim;
    }
}
int main(){
    deadline=C::now()+chrono::seconds(245);
    vector<pair<int,int>> xy;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)xy.emplace_back(i,j);
    for(int t=0;t<32;t++)wt[t]=pc(t);
    P p={0,1,2,3,4};
    do{
        array<int,32> f={};
        for(int t=1;t<32;t++)f[t]=f[t&(t-1)]|(1<<p[__builtin_ctz(t)]);
        perms.push_back(f);
    }while(next_permutation(p.begin(),p.end()));
    vector<pair<int,int>> cases;
    for(int tag=0;tag<1024;tag++){
        int g[5]={};
        for(int h=0;h<10;h++)if(tag>>h&1){
            auto [i,j]=xy[h];g[i]|=1<<j;g[j]|=1<<i;
        }
        bool ok=true;
        for(auto [i,j]:xy)if((g[i]>>j&1) && (g[i]&g[j]))ok=false;
        for(auto &f:perms){
            int image=0;
            for(int h=0;h<10;h++){
                auto [i,j]=xy[h];
                if(f[g[i]]&f[1<<j]){} // mapping below uses inverse look-up via edge masks
                int m=f[(1<<i)|(1<<j)];
                int l=__builtin_ctz(m),r=31-__builtin_clz(m);
                if(g[l]>>r&1)image|=1<<h;
            }
            if(image<tag){ok=false;break;}
        }
        if(ok)cases.emplace_back(-pc(tag),tag);
    }
    sort(cases.begin(),cases.end());
    for(auto [neg,tag]:cases){
        eX=-neg;xtag=tag;
        fill(xg,xg+5,0);
        for(int h=0;h<10;h++)if(tag>>h&1){
            auto [i,j]=xy[h];xg[i]|=1<<j;xg[j]|=1<<i;
        }
        for(int x=0;x<5;x++)dx[x]=pc(xg[x]);
        for(int t=0;t<32;t++){
            xn[t]=0;for(int x=0;x<5;x++)if(t>>x&1)xn[t]|=xg[x];
            ind[t]=!(xn[t]&t);
        }
        V stab;
        for(int j=0;j<(int)perms.size();j++){
            auto &f=perms[j];bool ok=true;
            for(int x=0;x<5;x++)if(f[xg[x]]!=xg[__builtin_ctz(f[1<<x])])ok=false;
            if(ok)stab.push_back(j);
        }
        // Swap the two 10-sets so a<=b. Then a<=25-eX by the five degree
        // caps on X. q=#intersecting cross pairs satisfies q>=b by the
        // degree caps on B, and 100+a+b+eX-q>=120 gives a>=20-eX.
        lo=20-eX;hi=25-eX;
        fill(aX,aX+5,0);
        long long old=profiles,leaf=leaves,val=valid;
        enumA(32,1,0,stab);
        printf("X=%d edges=%d A_profiles=%lld B_leaves=%lld feasible=%lld finished=%d\n",
               tag,eX,profiles-old,leaves-leaf,valid-val,!stop);
        fflush(stdout);
        if(stop)break;
    }
    printf("distinct non-C5-high families %d; exhaustive %d; total visits %lld\n",nrep,!stop,visits);
    for(int i=120;i<=125;i++)printf("red edges %d presentations %lld\n",i,byedges[i]);
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    f, exe = p/"struct.cpp", p/"struct"
    f.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(f), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=265)
```

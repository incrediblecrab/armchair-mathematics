```python
# Unresolved tallest-plane shards. Price the whole inside-line tuple before
# enumerating it, using cap bounds inherited from the least exterior heights.
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess

P=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(P,2)]
ps=[P[i]|P[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=ps[0]|ps[2]
Q=[s|t for s,t in combinations(ps,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in combinations(P,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
F=L+H
rs=[]
for h in H:
    r=set()
    for p in [0]+[v for v in P if v&h]:
        def part(rem,z):
            if not rem:r.add(tuple(sorted(z)));return
            b=rem&-rem;s=rem
            while s:
                if s&b:
                    v=s|p
                    if v in F:part(rem^s,z+(F.index(v),))
                    elif not p and s==b:part(rem^s,z)
                s=(s-1)&rem
        part(255^h,())
    rs.append(sorted(z for z in r if not any(set(z)<set(w) for w in r)))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>;using Plane=array<int,41>;
int L[28],H[41],T,C,K,it,ng,perm_[64][28],ix[28],gr[41],nl;
int lam[]={12,10,14,8,16,6,20,24,30,0,45,75};
const int D=12,inf=1000000;
int dv[41][6][6],dp_[41][6][6],lowy[41][6],V0,P0;
int root[D],tab[D][7][6],tail[D][7],xcap[6];
Line b0,ext;
Plane base,cap;
vector<int> in,out,ins[41],pen[28],adj[6],stab;
struct Pk{array<int,3> a;};
vector<Pk> local[41];
vector<array<int,5>> rest[41];
bool skew[28][28],timed;long long vis,supports,rootcut,tuples,nodes,fr,hits;
auto end_=chrono::steady_clock::now(),global_=end_;
int cb(int x){return x*x*x;}int c2(int x){return x*(x-1)/2;}int c3(int x){return x*(x-1)*(x-2)/6;}
int mh(int j,const Line& b){
    int z=0;for(auto &r:local[j]){
        auto a=r.a;z=max(z,b[a[0]]+b[a[1]]+(a[2]<0?0:b[a[2]]));
    }return z;
}
bool stop(){if(chrono::steady_clock::now()>end_)timed=true;return timed||hits;}
// floating arithmetic suggests a dual, integer charges alone reject.
bool obstruct(const Line& b,const Plane& h){
    for(int e=0;e<=8;++e){
        int p=e==8?0:1<<e,w[8]={},cash=12;vector<pair<int,int>> q;
        for(int l=0;l<28;++l)if(b[l]){
            if(!p)q.emplace_back(L[l],b[l]);else if(p&L[l]){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
        }
        if(cash<0)return true;
        for(int j=0;j<41;++j)if(h[j]&&(!p||(H[j]&p))){
            int d=h[j];for(int i=0;i<8;++i)if(H[j]>>i&1)d-=w[i];
            if(d>0)q.emplace_back(H[j]&~p,d);
        }
        int m=q.size(),n=m+8,bas[8];if(!m||n>=80)continue;
        double a[9][80]={};
        for(int i=0;i<8;++i){for(int j=0;j<m;++j)a[i][j]=(q[j].first>>i)&1;a[i][bas[i]=m+i]=1;a[i][n]=1;}
        for(int j=0;j<m;++j)a[8][j]=-q[j].second;
        for(int st=0;st<100;++st){
            int j=-1,r=-1;for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}if(j<0)break;
            for(int i=0;i<8;++i)if(a[i][j]>1e-8){
                double z=a[i][n]/a[i][j];
                if(r<0||z<a[r][n]/a[r][j]-1e-8||(fabs(z-a[r][n]/a[r][j])<1e-8&&bas[i]<bas[r]))r=i;
            }
            if(r<0)break;double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
            for(int i=0;i<9;++i)if(i!=r){double z=a[i][j];if(fabs(z)>1e-13)for(int t=0;t<=n;++t)a[i][t]-=z*a[r][t];}
            bas[r]=j;
        }
        if(a[8][n]<=cash+1e-8)continue;
        long long val=0,load[8]={};
        for(int i=0;i<8;++i)if(bas[i]<m&&fabs(a[i][n])<2){
            auto [s,d]=q[bas[i]];long long z=max(0LL,llround(100000*a[i][n]));val+=d*z;
            for(int j=0;j<8;++j)if(s>>j&1)load[j]+=z;
        }
        if(val>cash*(*max_element(load,load+8)))return true;
    }return false;
}
bool closure(Line& b,Plane& h,const Plane& ub,bool innerfixed){
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],mh(j,b));if(h[j]>ub[j])return false;}
        bool ch=false;
        for(int l=0;l<28;++l){
            if(!innerfixed&&ix[l]>=0)continue;
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(b[l]||ix[l]>=0)return false;b[l]=1;ch=true;}
        }
        if(!ch)return true;
    }
}
bool tighten(const Line& b,const Plane& h,Plane& ub,bool innerfixed){
    for(int l=0;l<28;++l){
        int m=ix[l]>=0?(innerfixed?b[l]:5):max(1,b[l]),s=0;
        for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m)return false;
        for(int j:pen[l])ub[j]=min(ub[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    for(int j=0;j<41;++j){
        int z=0;for(auto &r:rest[j])z=max(z,w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]+w[r[4]]);
        ub[j]=min(ub[j],12-z);if(ub[j]<h[j])return false;
    }return true;
}
pair<int,int> score(const Line& b,const Plane& h){
    int v=1728,p=165;for(int t:h){v-=cb(t);p-=c3(t);}
    for(int l=0;l<28;++l){int n=pen[l].size(),x=b[l],d=12+(n-1)*x;for(int j:pen[l])d-=h[j];
        v+=(n-1)*cb(x)-3*d*x*x;p+=(1-d)*c2(x)+(n-1)*c3(x);}
    return {v,p};
}
// For each group optimize excess y_j=c_j-x with sum y_j<=K. Entries
// -inf are merely conservative dummy scores, never substituted for a real state.
int group(int i,int x,int l,const Plane& h,const Plane& ub){
    int d[6]={};
    for(int j:adj[i]){
        int a=max(lowy[j][x],h[j]-x),z=min(K,ub[j]-x);
        for(int s=K;s>=0;--s){int best=-inf;
            for(int y=a;y<=min(s,z);++y)best=max(best,d[s-y]+dv[j][x][y]-l*dp_[j][x][y]);
            d[s]=best;
        }
    }
    return d[K]-3*K*x*x+l*(K-1)*c2(x);
}
int separate(int l,const Plane& h,const Plane& ub){
    int z=V0-l*(P0+1);
    for(int j=0;j<41;++j)if(j!=it&&gr[j]<0){
        int m=-inf;for(int y=h[j];y<=ub[j];++y)m=max(m,dv[j][0][y]-l*dp_[j][0][y]);z+=m;
    }return z;
}
void dfs(Line b,Plane h,Plane ub){
    if(timed||hits)return;if((++nodes&255)==0&&stop())return;
    if(!closure(b,h,ub,true)||!tighten(b,h,ub,true))return;
    auto [V,P]=score(b,h);if(V<1)return;
    array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j)if(j!=it){
        int x=gr[j]<0?0:b[in[gr[j]]];ub[j]=min(ub[j],x+K);
        if(ub[j]<h[j])return;
        int a=h[j]-x,z=ub[j]-x,d=dp_[j][x][a]-dp_[j][x][z];
        if(d>0){int t=a+1;while(dp_[j][x][t]>=dp_[j][x][a])++t;opt[n++]={d,j,t+x};gain+=d;}
    }
    if(P>=gain)return;
    for(int l:lam){
        int z=separate(l,h,ub);for(int i=0;i<nl;++i)z+=group(i,b[in[i]],l,h,ub);
        if(z<1)return;
    }
    if(obstruct(b,h)){++fr;return;}
    if(P<0){++hits;printf("VERIFY T=%d C=%d V=%d P=%d lines",T,C,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);puts("");fflush(stdout);return;}
    sort(opt.begin(),opt.begin()+n,greater<array<int,3>>());
    for(int i=0;i<n;++i){auto [d,j,t0]=opt[i];
        for(int t=ub[j];t>=t0;--t){if(timed||hits)return;auto hh=h,lim=ub;hh[j]=lim[j]=t;dfs(b,hh,lim);}
        ub[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void inside(int i,Line& b, array<int,D> z){
    if(timed||hits)return;
    for(int a=0;a<D;++a)if(z[a]+tail[a][i]<1)return;
    if(i==nl){
        for(int a:stab){int v=0;for(int l:in)if((v=b[perm_[a][l]]-b[l]))break;if(v<0)return;}
        ++tuples;auto hh=base,ub=cap;
        for(int j=0;j<41;++j)if(gr[j]>=0){int x=b[in[gr[j]]];hh[j]=max(hh[j],x+lowy[j][x]);ub[j]=min(ub[j],x+K);}
        dfs(b,hh,ub);return;
    }
    for(int x=0;x<=xcap[i];++x){
        b[in[i]]=x;if(mh(it,b)>C)break;
        auto w=z;for(int a=0;a<D;++a)w[a]+=tab[a][i][x];inside(i+1,b,w);
    }
    b[in[i]]=0;
}
void support(){
    stab.clear();
    for(int a=0;a<ng;++a){int z=0;for(int l:out)if((z=b0[perm_[a][l]]-b0[l]))break;
        if(z<0)return;if(!z)stab.push_back(a);}
    ++supports;ext=b0;base.fill(0);base[it]=C;cap.fill(C);
    for(int j=0;j<41;++j)if(j!=it&&gr[j]<0)cap[j]=K;
    if(!closure(ext,base,cap,false)||!tighten(ext,base,cap,false)){++rootcut;return;}
    int fre[28];V0=1728-cb(C);P0=165-c3(C);
    for(int l:out){int x=ext[l],n=pen[l].size(),d=12+(n-1)*x;
        V0+=(n-1)*cb(x)-3*d*x*x;P0+=(1-d)*c2(x)+(n-1)*c3(x);
        fre[l]=pen[l][0];for(int j:pen[l])if(gr[j]>=0){fre[l]=j;break;}}
    for(int i=0;i<nl;++i){
        int x=5;for(int l:out)if(b0[l]>=2&&skew[l][in[i]])x=min(x,8-b0[l]);
        for(int j:adj[i])x=min(x,cap[j]);xcap[i]=x;
    }
    for(int j=0;j<41;++j)if(j!=it){
        int i=gr[j],s=0,e=0;vector<int> bin;
        for(int l:ins[j])if(ix[l]<0){s+=ext[l]*ext[l];e+=c2(ext[l]);if(!ext[l]&&fre[l]!=j)bin.push_back(l);}
        for(int x=0;x<=(i<0?0:xcap[i]);++x){
            auto b=ext;if(i>=0)b[in[i]]=x;lowy[j][x]=max(0,mh(j,b)-x);
            int bonus[6]={};
            for(int mask=0;mask<(1<<(int)bin.size());++mask){
                auto bb=b;for(int t=0;t<(int)bin.size();++t)if(mask>>t&1)bb[bin[t]]=1;
                for(int y=max(0,mh(j,bb)-x);y<=K;++y)bonus[y]=max(bonus[y],__builtin_popcount((unsigned)mask));
            }
            for(int y=0;y<=K;++y){dv[j][x][y]=-cb(y)-3*x*y*y+3*s*(x+y)+bonus[y];
                dp_[j][x][y]=-c3(y)-x*c2(y)+e*(x+y);}
        }
    }
    array<int,D> z{};
    for(int a=0;a<D;++a){
        z[a]=separate(lam[a],base,cap);tail[a][nl]=0;
        for(int i=nl-1;i>=0;--i){int m=-inf;
            for(int x=0;x<=xcap[i];++x)m=max(m,tab[a][i][x]=group(i,x,lam[a],base,cap));
            tail[a][i]=m+tail[a][i+1];
        }
        if(z[a]+tail[a][0]<1){++rootcut;return;}
    }
    if(obstruct(ext,base)){++rootcut;return;}
    auto b=ext;inside(0,b,z);
}
void enumerate(int i){
    if(timed||hits)return;if((++vis&255)==0&&stop())return;
    if(i==(int)out.size()){support();return;}
    int l=out[i];enumerate(i+1);
    for(int v=2;v<=K;++v){
        b0[l]=v;bool ok=true;
        for(int m:out)if(m!=l&&b0[m]>=2&&((skew[l][m]&&b0[m]+v>=9)||
             (!(T&(L[l]|L[m]))&&!(L[m]&L[l])&&b0[m]+v>K))){ok=false;break;}
        for(int p=1;p<256&&ok;p*=2)if(p&T){
            int s=0;for(int m:out)if(L[m]&p)s+=b0[m];if(s>K)ok=false;}
        for(int j:pen[l])if(gr[j]<0&&mh(j,b0)>K){ok=false;break;}
        if(ok)for(int a=0;a<nl;++a){
            int s=0;for(int j:adj[a]){int z=0;for(int m:ins[j])z=max(z,b0[m]);s+=z;}
            if(s>K){ok=false;break;}}
        if(ok)enumerate(i+1);
    }b0[l]=0;
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((L[l]&H[j])==L[l]){pen[l].push_back(j);ins[j].push_back(l);}
        for(int p=1;p<256;p*=2)if(p&H[j]){Pk v{{-1,-1,-1}};int n=0;
            for(int l:ins[j])if(p&L[l])v.a[n++]=l;local[j].push_back(v);}
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))local[j].push_back({{l,m,-1}});
        int n;if(scanf("%d",&n)!=1)return 2;rest[j].resize(n);for(auto &r:rest[j])for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    }
    for(int l=0;l<28;++l)for(int m=0;m<28;++m){skew[l][m]=true;
        for(int j:pen[l])if((L[m]&H[j])==L[m])skew[l][m]=false;}
    global_=chrono::steady_clock::now()+chrono::seconds(256);
    int sec;
    while(scanf("%d%d%d%d",&T,&C,&sec,&ng)==4){
        for(int a=0;a<ng;++a)for(int &x:perm_[a])if(scanf("%d",&x)!=1)return 2;
        K=12-C;it=find(H,H+41,T)-H;in=ins[it];nl=in.size();out.clear();fill(ix,ix+28,-1);fill(gr,gr+41,-1);
        for(auto &z:adj)z.clear();for(int i=0;i<nl;++i){ix[in[i]]=i;for(int j:pen[in[i]])if(j!=it){gr[j]=i;adj[i].push_back(j);}}
        for(int l=0;l<28;++l)if(ix[l]<0)out.push_back(l);
        b0.fill(0);vis=supports=rootcut=tuples=nodes=fr=hits=0;end_=min(global_,chrono::steady_clock::now()+chrono::seconds(sec));
        timed=chrono::steady_clock::now()>=end_;enumerate(0);
        printf("C=%d Tmask=%d ext_patterns=%lld exact_root_cuts=%lld surviving_tuples=%lld event_nodes=%lld fractional_cuts=%lld %s\n",
            C,T,supports,rootcut,tuples,nodes,fr,hits?"VERIFY":timed?"INCOMPLETE":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
# Split time across the new searches; no deadline is an exclusion.
data=[*H,*L]
for r in rs:
    data.append(len(r))
    for z in r:data.extend(z+(69,)*(5-len(z)))
for C,T,sec in [(8,51,70),(7,21,48),(7,7,48),(7,11,48),(7,170,23),(7,51,19)]:
    gr=[g for g in aut if g[T]==T]
    data.extend((T,C,sec,len(gr),*(L.index(g[l]) for g in gr for l in L)))
with tempfile.TemporaryDirectory() as d:
    pth=Path(d);(pth/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(pth/"s.cpp"),"-o",str(pth/"s")],check=True)
    subprocess.run([str(pth/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

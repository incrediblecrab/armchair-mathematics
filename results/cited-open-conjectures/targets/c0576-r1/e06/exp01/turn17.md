```python
# Reverse the branching order for tallest heights 7--9: enumerate nonbinary
# lines OUTSIDE the tallest plane T first. Optimize the inside heights and
# the off-T pencil excesses separately, using exact integer knapsacks.
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess

p=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(p,2)]
pairs=[p[i]|p[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=pairs[0]|pairs[2]
Q=[a|b for a,b in combinations(pairs,2) if a|b!=X]
H=sorted(Q+[sum(z) for z in combinations(p,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Ts=sorted({min(g[h] for g in aut) for h in H})
# Necessary packings complementary to a chosen plane demand, on [0,E]
# and [p,E]. These imply rigorous upper bounds even in a partial assignment.
F=L+H
rests=[]
for h in H:
    rr=set()
    for q in [0]+[v for v in p if v&h]:
        def part(rem,z):
            if not rem:rr.add(tuple(sorted(z)));return
            b=rem&-rem;s=rem
            while s:
                if s&b:
                    v=s|q
                    if v in F:part(rem^s,z+(F.index(v),))
                    elif not q and s==b:part(rem^s,z)
                s=(s-1)&rem
        part(255^h,())
    rests.append(sorted(z for z in rr if not any(set(z)<set(w) for w in rr)))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>;
int L[28],H[41],T,it,C,k,ng,g[64][28],grp[41],ix[28],fre[28];
Line big; vector<int> in,out,ins[41],pen[28],adj[6];vector<vector<int>> pk[41];
vector<array<int,5>> rest[41];vector<array<int,6>> inside;
int loh[41][6],vb[41][6][6],pe[41][6][6],baseV,baseP;
bool skew[28][28],timed;long long ns,nt,np,pass,ds,vc,ic,cut,opens,enumct;
auto until_=chrono::steady_clock::now(),global_=until_;
int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}int cb(int t){return t*t*t;}
int mh(int j,const Line& b){int m=0;for(auto &z:pk[j]){int s=0;for(int l:z)s+=b[l];m=max(m,s);}return m;}
bool stop(){if(chrono::steady_clock::now()>until_)timed=true;return timed||opens;}
pair<int,int> score(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cb(t);P-=c3(t);}
    for(int l=0;l<28;++l){
        int n=pen[l].size(),v=b[l],d=12+(n-1)*v;
        for(int j:pen[l])d-=h[j];
        V+=(n-1)*cb(v)-3*d*v*v;P+=(1-d)*c2(v)+(n-1)*c3(v);
    }
    return {V,P};
}
bool obstruction(const Line& b,const Plane& h){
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
        for(int i=0;i<8;++i){
            for(int j=0;j<m;++j)a[i][j]=(q[j].first>>i)&1;
            a[i][bas[i]=m+i]=1;a[i][n]=1;
        }
        for(int j=0;j<m;++j)a[8][j]=-q[j].second;
        for(int st=0;st<100;++st){
            int j=-1,r=-1;
            for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}if(j<0)break;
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
    }
    return false;
}
int xpos(int j,const Line& b){return grp[j]<0?0:b[in[grp[j]]];}
void events(Line b,Plane h,Plane ub){
    if(timed||opens)return;if((++ds&127)==0&&stop())return;
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],mh(j,b));if(h[j]>ub[j]){++cut;return;}}
        bool ch=false;
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){
                if(b[l]||ix[l]>=0){++cut;return;}
                b[l]=1;ch=true;
            }
        }
        if(!ch)break;
    }
    auto [V,P]=score(b,h);
    // If any nef completion exists the closure inherits its top witnesses,
    // is locally nef by construction, and has no smaller volume.
    if(V<1){++vc;return;}
    for(int l=0;l<28;++l){
        int m=(b[l]||ix[l]>=0)?b[l]:1,s=0;for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m){++cut;return;}
        for(int j:pen[l])ub[j]=min(ub[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j){
        for(auto &r:rest[j])ub[j]=min(ub[j],12-w[r[0]]-w[r[1]]-w[r[2]]-w[r[3]]-w[r[4]]);
        if(ub[j]<h[j]){++cut;return;}if(j==it)continue;
        int x=xpos(j,b),a=h[j]-x,z=ub[j]-x;
        int d=pe[j][x][a]-pe[j][x][z];
        if(d>0){int t=a+1;while(pe[j][x][t]>=pe[j][x][a])++t;opt[n++]={d,j,t+x};gain+=d;}
    }
    if(P>=gain){++cut;return;}
    // For a fixed inside tuple the tables separate over each residual pencil.
    for(int lam:{10,12,8,14,16,6,20,24,30}){
        int tot=baseV-lam*(baseP+1);
        for(int l:in){int x=b[l];tot+=-3*k*x*x+lam*(k-1)*c2(x);}
        for(int j=0;j<41;++j)if(j!=it&&grp[j]<0){
            int m=-1000000;for(int y=h[j];y<=ub[j];++y)m=max(m,vb[j][0][y]-lam*pe[j][0][y]);tot+=m;
        }
        for(int i=0;i<(int)in.size();++i){
            int x=b[in[i]],dp[6]={};
            for(int j:adj[i]){
                int a=h[j]-x,z=ub[j]-x;
                for(int s=k;s>=0;--s){
                    int m=-1000000;for(int y=a;y<=min(z,s);++y)m=max(m,dp[s-y]+vb[j][x][y]-lam*pe[j][x][y]);dp[s]=m;
                }
            }
            tot+=dp[k];
        }
        if(tot<1){++cut;return;}
    }
    if(obstruction(b,h)){++ic;return;}
    if(P<0){++opens;printf("VERIFY T=%d C=%d V=%d P=%d lines",T,C,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);puts("");fflush(stdout);return;}
    sort(opt.begin(),opt.begin()+n,greater<array<int,3>>());
    for(int i=0;i<n;++i){
        auto [d,j,t0]=opt[i];
        for(int t=ub[j];t>=t0;--t){if(timed||opens)return;auto hh=h,lim=ub;hh[j]=lim[j]=t;events(b,hh,lim);}
        ub[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void support(){
    vector<int> stab;
    for(int a=0;a<ng;++a){
        int s=0;for(int l:out)if((s=big[g[a][l]]-big[l]))break;
        if(s<0)return;if(!s)stab.push_back(a);
    }
    ++ns;baseV=1728-cb(C);baseP=165-c3(C);
    for(int l:out){
        int v=big[l],n=pen[l].size(),d=12+(n-1)*v;
        baseV+=(n-1)*cb(v)-3*d*v*v;baseP+=(1-d)*c2(v)+(n-1)*c3(v);
        fre[l]=pen[l][0];for(int j:pen[l])if(grp[j]>=0){fre[l]=j;break;}
    }
    for(int j=0;j<41;++j)if(j!=it){
        int i=grp[j],s=0,e=0;vector<int> bin;
        for(int l:ins[j])if(ix[l]<0){s+=big[l]*big[l];e+=c2(big[l]);if(!big[l]&&fre[l]!=j)bin.push_back(l);}
        for(int x=0;x<=(i<0?0:5);++x){
            Line b=big;if(i>=0)b[in[i]]=x;loh[j][x]=max(0,mh(j,b)-x);
            int bonus[6]={};
            for(int mask=0;mask<(1<<(int)bin.size());++mask){
                auto bb=b;for(int w=0;w<(int)bin.size();++w)if(mask>>w&1)bb[bin[w]]=1;
                for(int y=max(0,mh(j,bb)-x);y<=k;++y)bonus[y]=max(bonus[y],__builtin_popcount((unsigned)mask));
            }
            for(int y=0;y<=k;++y){
                vb[j][x][y]=-cb(y)-3*x*y*y+3*s*(x+y)+bonus[y];
                pe[j][x][y]=-c3(y)-x*c2(y)+e*(x+y);
            }
        }
    }
    vector<int> allowed;
    for(int id=0;id<(int)inside.size();++id){
        auto &z=inside[id];bool ok=true;
        for(int a:stab){
            int s=0;for(int i=0;i<(int)in.size()&&!s;++i)s=z[ix[g[a][in[i]]]]-z[i];
            if(s<0){ok=false;break;}
        }
        for(int i=0;i<(int)in.size()&&ok;++i)if(z[i]>=2){
            for(int l:out)if(big[l]>=2&&big[l]+z[i]>=9&&skew[l][in[i]]){ok=false;break;}
        }
        if(ok)allowed.push_back(id);
    }
    nt+=allowed.size();
    for(int lam:{12,10,14,8,16,6,20,24,30,0,45,75}){
        if(allowed.empty())return;
        int base=baseV-lam*(baseP+1),tab[6][6]={};
        for(int j=0;j<41;++j)if(j!=it&&grp[j]<0){
            int m=-1000000;for(int y=loh[j][0];y<=k;++y)m=max(m,vb[j][0][y]-lam*pe[j][0][y]);base+=m;
        }
        for(int i=0;i<(int)in.size();++i)for(int x=0;x<=5;++x){
            int dp[6]={};for(int j:adj[i])for(int s=k;s>=0;--s){
                int m=-1000000;
                for(int y=loh[j][x];y<=s&&x+y<=C;++y)m=max(m,dp[s-y]+vb[j][x][y]-lam*pe[j][x][y]);dp[s]=m;
            }
            tab[i][x]=dp[k]-3*k*x*x+lam*(k-1)*c2(x);
        }
        int n=0;for(int id:allowed){int z=base;
            for(int i=0;i<(int)in.size();++i)z+=tab[i][inside[id][i]];
            if(z>=1)allowed[n++]=id;
        }allowed.resize(n);
    }
    np+=allowed.size();
    for(int id:allowed){
        if(timed||opens)return;
        auto b=big;for(int i=0;i<(int)in.size();++i)b[in[i]]=inside[id][i];
        Plane h{},ub{};h[it]=ub[it]=C;
        for(int j=0;j<41;++j)if(j!=it){int x=xpos(j,b);h[j]=x+loh[j][x];ub[j]=min(C,x+k);}
        events(b,h,ub);
    }
}
void enumerate(int i){
    if(timed||opens)return;if((++enumct&127)==0&&stop())return;
    if(i==(int)out.size()){support();return;}
    int l=out[i];enumerate(i+1);
    for(int v=2;v<=k;++v){
        big[l]=v;bool ok=true;
        for(int m:out)if(m!=l&&big[m]>=2&&skew[l][m]&&big[m]+v>=9){ok=false;break;}
        // [empty,E] forces matching cost on the complement of T <= k.
        if(!(T&L[l]))for(int m:out)if(!(T&L[m])&&!(L[m]&L[l])&&big[m]+v>k){ok=false;break;}
        for(int p=1;p<256&&ok;p*=2)if(p&T){
            int s=0;for(int m:out)if(L[m]&p)s+=big[m];if(s>k)ok=false;
        }
        for(int j:pen[l])if(grp[j]<0&&mh(j,big)>k){ok=false;break;}
        if(ok)for(int a=0;a<(int)in.size();++a){
            int s=0;
            for(int j:adj[a]){int z=0;for(int m:ins[j])z=max(z,big[m]);s+=z;}
            if(s>k){ok=false;break;}
        }
        if(ok)enumerate(i+1);
    }
    big[l]=0;
}
void inner(int i,array<int,6>& z){
    if(i==(int)in.size()){inside.push_back(z);return;}
    for(int t=0;t<=5;++t){big[in[i]]=z[i]=t;if(mh(it,big)<=C)inner(i+1,z);}big[in[i]]=0;
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((H[j]&L[l])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(p&H[j]){vector<int> v;for(int l:ins[j])if(p&L[l])v.push_back(l);pk[j].push_back(v);}
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))pk[j].push_back({l,m});
        int n;if(scanf("%d",&n)!=1)return 2;rest[j].resize(n);for(auto &r:rest[j])for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    }
    for(int l=0;l<28;++l)for(int m=0;m<28;++m){
        skew[l][m]=true;for(int j:pen[l])if((H[j]&L[m])==L[m])skew[l][m]=false;
    }
    global_=chrono::steady_clock::now()+chrono::seconds(253);
    while(scanf("%d%d%d",&T,&C,&ng)==3){
        for(int a=0;a<ng;++a)for(int &x:g[a])if(scanf("%d",&x)!=1)return 2;
        it=find(H,H+41,T)-H;k=12-C;in=ins[it];out.clear();big.fill(0);fill(ix,ix+28,-1);fill(grp,grp+41,-1);
        for(auto &v:adj)v.clear();
        for(int a=0;a<(int)in.size();++a){ix[in[a]]=a;for(int j:pen[in[a]])if(j!=it){grp[j]=a;adj[a].push_back(j);}}
        for(int l=0;l<28;++l)if(ix[l]<0)out.push_back(l);
        inside.clear();array<int,6> z{};inner(0,z);
        ns=nt=np=pass=ds=vc=ic=cut=opens=enumct=0;
        until_=min(global_,chrono::steady_clock::now()+chrono::seconds(C==9?24:C==8?18:8));
        timed=chrono::steady_clock::now()>=until_;enumerate(0);
        printf("C=%d Tmask=%d exterior_orbits=%lld inside_assignments=%lld pass_root_price=%lld event_nodes=%lld volume=%lld fractional=%lld %s\n",
            C,T,ns,nt,np,ds,vc,ic,opens?"VERIFY VECTOR":timed?"INCOMPLETE":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
data=[*H,*L]
for rs in rests:
    data.append(len(rs))
    for r in rs:data.extend(r+(69,)*(5-len(r)))
for C in (9,8,7):
    for T in Ts:
        gr=[g for g in aut if g[T]==T]
        data.extend((T,C,len(gr),*(L.index(g[l]) for g in gr for l in L)))
with tempfile.TemporaryDirectory() as d:
    pth=Path(d);(pth/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(pth/"s.cpp"),"-o",str(pth/"s")],check=True)
    subprocess.run([str(pth/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

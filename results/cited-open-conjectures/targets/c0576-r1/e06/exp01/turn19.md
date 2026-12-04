```python
# Last unresolved shard: tallest plane 1256 of height 7, all lines <=5.
# Its complement 3478 is also a plane. Price the triples p+i+j jointly
# using BOTH the point budget at p in 1256 and the pencil budget at ij.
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
T=51; J=255^T
assert T in H and J in H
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
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        g=[sum(img[i] for i in range(8) if a>>i&1) for a in range(256)]
        if g[T]==T:aut.append(g)
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>;using Plane=array<int,41>;using Tab=array<array<int,8>,41>;
constexpr int T=51,J=204,C=7,K=5,inf=1000000,D=10;
const int lam[D]={12,10,14,8,16,6,20,24,30,0};
int L[28],H[41],it,ij,ng,perm_[64][28],ix[28],gr[41],pairl[3][2],cell[3][2][4];
int pidx[8],v0,p0,xcap[6],vt[41][6][6],et[41][6][6],ly[41][6],tb[D][6][6],tail[D][7];
Line big,ext;Plane base,cap;
vector<int> in,out,ins[41],pen[28],adj[6],stab;
vector<array<int,3>> local[41];vector<array<int,5>> rest[41];
bool skew[28][28],expired,hit;
long long visits,nodes,fr,priced,tuples,tot[23]={},done_[23]={},badclock=0;
using Clock=chrono::steady_clock;
auto deadline_=Clock::now();
int cb(int t){return t*t*t;}int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}
int mh(int j,const Line& b){int m=0;for(auto a:local[j])m=max(m,b[a[0]]+b[a[1]]+(a[2]<0?0:b[a[2]]));return m;}
bool stop(){if(Clock::now()>deadline_)expired=true;return expired||hit;}
bool close(Line& b,Plane& h,const Plane& u,bool fixed){
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],mh(j,b));if(h[j]>u[j])return false;}
        bool ch=false;
        for(int l=0;l<28;++l){
            if(!fixed&&ix[l]>=0)continue;
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(ix[l]>=0||b[l])return false;b[l]=1;ch=true;}
        }if(!ch)return true;
    }
}
bool tighten(const Line& b,const Plane& h,Plane& u,bool fixed){
    for(int l=0;l<28;++l){
        int m=ix[l]>=0?(fixed?b[l]:5):max(1,b[l]),s=0;
        for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m)return false;
        for(int j:pen[l])u[j]=min(u[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    for(int j=0;j<41;++j){
        int z=0;for(auto &r:rest[j])z=max(z,w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]+w[r[4]]);
        u[j]=min(u[j],12-z);if(u[j]<h[j])return false;
    }return true;
}
pair<int,int> score(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cb(t);P-=c3(t);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),x=b[l],d=12+(k-1)*x;for(int j:pen[l])d-=h[j];
        V+=(k-1)*cb(x)-3*d*x*x;P+=(1-d)*c2(x)+(k-1)*c3(x);
    }return {V,P};
}
// A failed dual reconstruction never rejects a state.
bool obstruction(const Line& b,const Plane& h){
    for(int e=0;e<=8;++e){
        int p=e==8?0:1<<e,w[8]={},cash=12;vector<pair<int,int>> q;
        for(int l=0;l<28;++l)if(b[l]){
            if(!p)q.emplace_back(L[l],b[l]);else if(L[l]&p){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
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
    }return false;
}
// For an opposite pair e,f in J the two sets of cells (p+e,p+f)
// share only their point p. Their height sum is <=5 by packing with T
// on [p,E]. Independently each column is subject to its own line pencil,
// including the common plane J of height d. Min of the two integer upper
// bounds in EACH block is still an upper bound. Maximize over d only once.
int outside(const Tab& f,const Line& b,const Plane& h,const Plane& u){
    int z[6]={};
    for(int k=0;k<3;++k){
        int row=0,cols[2][13],cash[2],m[2];
        for(int a=0;a<4;++a){
            int j=cell[k][0][a],g=cell[k][1][a],best=-inf;
            if(j<0&&g<0)continue;
            for(int t=j<0?0:h[j];t<=(j<0?0:u[j]);++t)
                for(int s=g<0?0:h[g];s<=min(K-t,g<0?0:u[g]);++s)
                    best=max(best,(j<0?0:f[j][t])+(g<0?0:f[g][s]));
            row+=best;
        }
        for(int a=0;a<2;++a){
            int l=pairl[k][a];m[a]=max(1,b[l]);cash[a]=12-m[a];
            for(int j:pen[l])if(gr[j]>=0)cash[a]-=max(0,h[j]-m[a]);
            int *dp=cols[a];fill(dp,dp+13,0);
            for(int p=0;p<4;++p)if(int j=cell[k][a][p];j>=0){
                for(int s=12;s>=0;--s){int best=-inf;
                    for(int t=h[j];t<=u[j];++t){int w=max(0,t-m[a]);if(w>s)break;best=max(best,dp[s-w]+f[j][t]);}
                    dp[s]=best;
                }
            }
        }
        for(int d=h[ij];d<=u[ij];++d){
            int a=cash[0]-max(0,d-m[0]),b1=cash[1]-max(0,d-m[1]);
            z[d]+=(a<0||b1<0)?-inf:min(row,cols[0][a]+cols[1][b1]);
        }
    }
    int best=-inf;for(int d=h[ij];d<=u[ij];++d)best=max(best,z[d]+f[ij][d]);return best;
}
int innerprice(int i,int x,const Tab& f,const Plane& h,const Plane& u){
    int dp[6]={};
    for(int j:adj[i])for(int s=K;s>=0;--s){
        int best=-inf;
        for(int y=max(0,h[j]-x);y<=min(s,u[j]-x);++y)best=max(best,dp[s-y]+f[j][x+y]);
        dp[s]=best;
    }
    return dp[K];
}
void events(Line b,Plane h,Plane u){
    if(expired||hit)return;if((++nodes&255)==0&&stop())return;
    if(!close(b,h,u,true)||!tighten(b,h,u,true))return;
    auto [V,P]=score(b,h);if(V<1)return;
    Tab gainV{},gainP{},f{};array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j){
        int x=gr[j]<0?0:b[in[gr[j]]];if(j!=it)u[j]=min(u[j],x+K);
        if(u[j]<h[j])return;
        int sq=0,e=0;for(int l:ins[j]){sq+=b[l]*b[l];e+=c2(b[l]);}
        int a=h[j];for(int t=a;t<=u[j];++t){
            gainV[j][t]=cb(a)-cb(t)+3*sq*(t-a);
            gainP[j][t]=c3(a)-c3(t)+e*(t-a);
        }
        int d=-gainP[j][u[j]];if(d>0){
            int t=a+1;while(gainP[j][t]>=0)++t;opt[n++]={d,j,t};gain+=d;
        }
    }
    if(P>=gain)return;
    // A formerly zero exterior line lifted to 1 contributes
    // sum(t)-12-2*delta <= sum(t-h) - (12-sum(h)).
    // Distribute that slack over its pencil. An optional line with
    // 3*(sum(ub)-12)<=2*(k-1) cannot make any positive contribution.
    for(int l:out)if(!b[l]){
        int su=0,slack=12;for(int j:pen[l]){su+=u[j];slack-=h[j];}
        if(3*(su-12)<=2*((int)pen[l].size()-1))continue;
        int jj[8],n1=0;for(int j:pen[l])if(u[j]>h[j])jj[n1++]=j;
        sort(jj,jj+n1,[&](int a,int d){return gainP[a][u[a]]<gainP[d][u[d]];});
        for(int i=0;i<n1;++i){
            int j=jj[i],allow=min(slack,u[j]-h[j]);slack-=allow;
            for(int t=h[j]+allow+1;t<=u[j];++t)gainV[j][t]+=t-h[j]-allow;
        }
    }
    for(int l:lam){
        for(int j=0;j<41;++j)for(int t=h[j];t<=u[j];++t)f[j][t]=gainV[j][t]-l*gainP[j][t];
        int z=V-l*(P+1)+outside(f,b,h,u);
        for(int i=0;i<6;++i)z+=innerprice(i,b[in[i]],f,h,u);
        if(z<1){++priced;return;}
    }
    if(obstruction(b,h)){++fr;return;}
    if(P<0){hit=true;printf("VERIFY V=%d P=%d lines",V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);puts("");fflush(stdout);return;}
    sort(opt.begin(),opt.begin()+n,greater<array<int,3>>());
    for(int i=0;i<n;++i){auto [d,j,t0]=opt[i];
        for(int t=u[j];t>=t0;--t){if(expired||hit)return;auto hh=h,ub=u;hh[j]=ub[j]=t;events(b,hh,ub);}
        u[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void inner(int i,Line& b,array<int,D> z){
    if(expired||hit)return;
    for(int a=0;a<D;++a)if(z[a]+tail[a][i]<1)return;
    if(i==6){
        for(int a:stab){int v=0;for(int l:in)if((v=b[perm_[a][l]]-b[l]))break;if(v<0)return;}
        ++tuples;auto hh=base,ub=cap;
        for(int j=0;j<41;++j)if(gr[j]>=0){int x=b[in[gr[j]]];hh[j]=max(hh[j],x+ly[j][x]);ub[j]=min(ub[j],x+K);}
        events(b,hh,ub);return;
    }
    for(int x=0;x<=xcap[i];++x){b[in[i]]=x;if(mh(it,b)>C)break;
        auto w=z;for(int a=0;a<D;++a)w[a]+=tb[a][i][x];inner(i+1,b,w);}
    b[in[i]]=0;
}
void solve(){
    ext=big;base.fill(0);base[it]=C;cap.fill(C);for(int j=0;j<41;++j)if(j!=it&&gr[j]<0)cap[j]=K;
    if(!close(ext,base,cap,false)||!tighten(ext,base,cap,false))return;
    for(int i=0;i<6;++i){
        int x=5;for(int l:out)if(big[l]>=2&&skew[l][in[i]])x=min(x,8-big[l]);
        for(int j:adj[i])x=min(x,cap[j]);xcap[i]=x;
    }
    int fre[28];v0=1728-cb(C);p0=165-c3(C);
    for(int l:out){int x=ext[l],k=pen[l].size(),d=12+(k-1)*x;
        v0+=(k-1)*cb(x)-3*d*x*x;p0+=(1-d)*c2(x)+(k-1)*c3(x);
        fre[l]=pen[l][0];for(int j:pen[l])if(gr[j]>=0){fre[l]=j;break;}}
    for(int j=0;j<41;++j)if(j!=it){
        int i=gr[j],s=0,e=0;vector<int> bin;
        for(int l:ins[j])if(ix[l]<0){s+=ext[l]*ext[l];e+=c2(ext[l]);if(!ext[l]&&fre[l]!=j)bin.push_back(l);}
        for(int x=0;x<=(i<0?0:xcap[i]);++x){
            auto b=ext;if(i>=0)b[in[i]]=x;ly[j][x]=max(0,mh(j,b)-x);
            int bonus[6]={};
            for(int mask=0;mask<(1<<(int)bin.size());++mask){
                auto bb=b;for(int a=0;a<(int)bin.size();++a)if(mask>>a&1)bb[bin[a]]=1;
                for(int y=max(0,mh(j,bb)-x);y<=K;++y)bonus[y]=max(bonus[y],__builtin_popcount((unsigned)mask));
            }
            for(int y=0;y<=K;++y){vt[j][x][y]=-cb(y)-3*x*y*y+3*s*(x+y)+bonus[y];
                et[j][x][y]=-c3(y)-x*c2(y)+e*(x+y);}
        }
    }
    array<int,D> z{};Tab f{};
    for(int a=0;a<D;++a){
        int l=lam[a];for(int j=0;j<41;++j)if(j!=it&&gr[j]<0)for(int t=base[j];t<=cap[j];++t)f[j][t]=vt[j][0][t]-l*et[j][0][t];
        z[a]=v0-l*(p0+1)+outside(f,ext,base,cap);tail[a][6]=0;
        for(int i=5;i>=0;--i){int top=-inf;
            for(int x=0;x<=xcap[i];++x){
                Plane h=base,u=cap;
                for(int j:adj[i]){
                    h[j]=max(h[j],x+ly[j][x]);u[j]=min(u[j],x+K);
                    for(int t=h[j];t<=u[j];++t)f[j][t]=vt[j][x][t-x]-l*et[j][x][t-x];
                }
                top=max(top,tb[a][i][x]=innerprice(i,x,f,h,u)-3*K*x*x+l*(K-1)*c2(x));
            }tail[a][i]=top+tail[a][i+1];
        }
        if(z[a]+tail[a][0]<1)return;
    }
    if(obstruction(ext,base))return;
    stab.clear();for(int a=0;a<ng;++a){bool ok=true;for(int l:out)if(big[perm_[a][l]]!=big[l]){ok=false;break;}if(ok)stab.push_back(a);}
    auto b=ext;inner(0,b,z);
}
using Pattern=array<unsigned char,22>;
vector<Pattern> jobs[23];
void enumerate(int i,int n){
    if(i==(int)out.size()){
        for(int a=0;a<ng;++a){int s=0;for(int l:out)if((s=big[perm_[a][l]]-big[l]))break;if(s<0)return;}
        Pattern p{};for(int k=0;k<22;++k)p[k]=big[out[k]];
        jobs[n].push_back(p);++tot[n];return;
    }
    int l=out[i];enumerate(i+1,n);
    for(int v=2;v<=K;++v){
        big[l]=v;bool ok=true;
        for(int m:out)if(m!=l&&big[m]>=2&&((skew[l][m]&&big[m]+v>=9)||
              (!(T&(L[l]|L[m]))&&!(L[m]&L[l])&&big[m]+v>K))){ok=false;break;}
        for(int p=1;p<256&&ok;p*=2)if(p&T){int s=0;for(int m:out)if(p&L[m])s+=big[m];if(s>K)ok=false;}
        for(int j:pen[l])if(gr[j]<0&&mh(j,big)>K){ok=false;break;}
        if(ok)for(int a=0;a<6;++a){
            int s=0;for(int j:adj[a]){int z=0;for(int m:ins[j])z=max(z,big[m]);s+=z;}if(s>K){ok=false;break;}}
        if(ok)enumerate(i+1,n+1);
    }big[l]=0;
}
int main(){
    deadline_=Clock::now()+chrono::seconds(254);
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    it=find(H,H+41,T)-H;ij=find(H,H+41,J)-H;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((L[l]&H[j])==L[l]){pen[l].push_back(j);ins[j].push_back(l);}
        for(int p=1;p<256;p*=2)if(p&H[j]){array<int,3> a={-1,-1,-1};int n=0;
            for(int l:ins[j])if(p&L[l])a[n++]=l;local[j].push_back(a);}
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))local[j].push_back({l,m,-1});
        int n;if(scanf("%d",&n)!=1)return 2;rest[j].resize(n);for(auto &r:rest[j])for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    }
    if(scanf("%d",&ng)!=1)return 2;for(int a=0;a<ng;++a)for(int &v:perm_[a])if(scanf("%d",&v)!=1)return 2;
    for(int l=0;l<28;++l)for(int m=0;m<28;++m){skew[l][m]=true;for(int j:pen[l])if((L[m]&H[j])==L[m])skew[l][m]=false;}
    in=ins[it];fill(ix,ix+28,-1);fill(gr,gr+41,-1);
    for(int i=0;i<6;++i){ix[in[i]]=i;for(int j:pen[in[i]])if(j!=it){gr[j]=i;adj[i].push_back(j);}}
    for(int l=0;l<28;++l)if(ix[l]<0)out.push_back(l);
    int seen[41]={};seen[it]=seen[ij]=1;for(int i=0;i<6;++i)for(int j:adj[i])++seen[j];
    int k=0;for(int e:ins[ij])if(L[e]<(J^L[e])){
        int f=find(L,L+28,J^L[e])-L;pairl[k][0]=e;pairl[k][1]=f;
        for(int a=0;a<2;++a){int p1=0;for(int p=1;p<256;p*=2)if(p&T){
            int j=find(H,H+41,p|L[pairl[k][a]])-H;cell[k][a][p1++]=j==41?-1:j;if(j<41)++seen[j];
        }}++k;
    }
    if(k!=3||any_of(seen,seen+41,[](int z){return z!=1;}))return 3;
    enumerate(0,0);
    printf("canonical exterior profiles by #nonbinary lines:");for(int n=0;n<23;++n)if(tot[n])printf(" %d:%lld",n,tot[n]);puts("");fflush(stdout);
    // Dense supports tend to close at the root. Count every completed
    // support, not a whole orbit-shard if interrupted partway through it.
    for(int n=22;n>=0;--n)if(tot[n]){
        for(auto &p:jobs[n]){
            if(stop())break;big.fill(0);for(int i=0;i<22;++i)big[out[i]]=p[i];solve();
            if(expired||hit)break;++done_[n];
        }
        printf("n=%d exact=%lld/%lld cumulative_tuples=%lld event_nodes=%lld price_cuts=%lld fractional=%lld\n",
            n,done_[n],tot[n],tuples,nodes,priced,fr);fflush(stdout);
    }
    long long rem=0;for(int n=0;n<23;++n)rem+=tot[n]-done_[n];
    printf("uncertified exterior profiles=%lld %s\n",rem,hit?"VERIFY VECTOR":rem?"INCOMPLETE":"EXACT EXCLUSION");
}
'''
data=[*H,*L]
for r in rs:
    data.append(len(r))
    for z in r:data.extend(z+(69,)*(5-len(z)))
data.extend([len(aut),*(L.index(g[l]) for g in aut for l in L)])
with tempfile.TemporaryDirectory() as d:
    pth=Path(d);(pth/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(pth/"s.cpp"),"-o",str(pth/"s")],check=True)
    subprocess.run([str(pth/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

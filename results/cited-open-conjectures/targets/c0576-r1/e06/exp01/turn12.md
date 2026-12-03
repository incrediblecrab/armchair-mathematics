```python
# Height six without a prescribed second line orbit. Search first b_B=6
# with all remaining lines <=2 (the complementary height-3 case was turn 11).
# Fix ONLY the nonbinary support; close binary heights as needed. Branch on
# an actual Euler-decreasing plane increment, not a whole pencil assignment.
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess

pt=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(pt,2)]
pairs=[pt[i]|pt[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=pairs[0]|pairs[2]
Q=[s|t for s,t in combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in combinations(pt,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Bs=sorted({min(g[l] for g in aut) for l in L})
flat=L+H
# All disjoint-demand budgets on [empty,E] and [p,E], deduplicated.
packs=set()
for U in [0]+pt:
    av=[i for i,s in enumerate(flat) if sub(U,s)]
    def rec(pos,mask,T):
        for k in range(pos,len(av)):
            i=av[k];s=flat[i]&~U
            if s&mask:continue
            t=T+(i,)
            if len(t)>=2:packs.add(t)
            rec(k+1,mask|s,t)
    rec(0,0,())
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>;
int H[41],L[28],B,ib,u,maxsmall,freebonus[28],cv,cp;
int Vtab[41][7],Ptab[41][7],autL[64][28],ng;
Line big{},can{}; Plane cap{};
vector<int> ins[41],pen[28],cand;
vector<vector<int>> local[41];
vector<array<int,4>> top;
long long supports,nodes,cf,iv,vv,price,opened;
auto global_=chrono::steady_clock::now(),until_=global_;
bool timeout_;
int cube(int j){return j*j*j;}
int C2(int j){return j*(j-1)/2;}
int C3(int j){return j*(j-1)*(j-2)/6;}
int mh(int j,const Line& b){
    int t=0;for(auto &a:local[j]){int z=0;for(int l:a)z+=b[l];t=max(t,z);}return t;
}
bool close(Line& b,Plane& h,const Plane& lim){
    bool ch=true;
    while(ch){
        ch=false;
        for(int j=0;j<41;++j){int t=mh(j,b);
            if(t>lim[j])return false;if(t>h[j]){ch=true;h[j]=t;}}
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(b[l]||!can[l])return false;b[l]=1;ch=true;}
        }
    }
    return true;
}
pair<int,int> score(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cube(t);P-=C3(t);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),j=b[l],d=12+(k-1)*j;
        for(int f:pen[l])d-=h[f];
        V+=(k-1)*cube(j)-3*d*j*j;P+=(1-d)*C2(j)+(k-1)*C3(j);
    }
    return {V,P};
}
// Use a tableau to propose fractional packings; reject only when the
// nonnegative INTEGER loads and demands certify a strict budget violation.
bool reject(const vector<pair<int,int>>& q,int cash){
    if(cash<0)return true;
    int m=q.size(),n=m+8,bas[8]; if(!m||n>=84)return false;
    double a[9][84]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(q[i].first>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-q[i].second;
    for(int k=0;k<110;++k){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double x=a[e][n]/a[e][j];
            if(r<0||x<a[r][n]/a[r][j]-1e-8||
               (fabs(x-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
        }
        if(r<0)return false;
        double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
        for(int e=0;e<9;++e)if(e!=r){
            double f=a[e][j];if(fabs(f)<1e-13)continue;
            for(int t=0;t<=n;++t)a[e][t]-=f*a[r][t];
        }
        bas[r]=j;
    }
    if(a[8][n]<cash+1e-8)return false;
    long long val=0,load[8]={};
    for(int e=0;e<8;++e)if(bas[e]<m){
        if(!(fabs(a[e][n])<2))return false;
        auto [s,h]=q[bas[e]];
        long long z=max(0LL,llround(100000*a[e][n]));
        val+=z*h;for(int k=0;k<8;++k)if(s>>k&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool obstruction(const Line& b,const Plane& h){
    for(int e=0;e<=8;++e){
        int p=e==8?0:(1<<e),w[8]={},cash=12;vector<pair<int,int>> q;
        for(int l=0;l<28;++l)if(b[l]){
            if(!p)q.emplace_back(L[l],b[l]);
            else if(L[l]&p){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
        }
        for(int j=0;j<41;++j)if(h[j]&&(!p||(H[j]&p))){
            int t=h[j];for(int k=0;k<8;++k)if(H[j]>>k&1)t-=w[k];
            if(t>0)q.emplace_back(H[j]&~p,t);
        }
        if(reject(q,cash))return true;
    }
    return false;
}
void tables(const Plane& h){
    cv=1728;cp=165;
    for(int l=0;l<28;++l){
        int k=pen[l].size(),b=big[l],d=12+(k-1)*b;
        cv+=(k-1)*cube(b)-3*d*b*b;cp+=(1-d)*C2(b)+(k-1)*C3(b);
        freebonus[l]=pen[l][0];
        for(int j:pen[l])if(h[j]>h[freebonus[l]])freebonus[l]=j;
    }
    for(int j=0;j<41;++j){
        int s2=0,e2=0;vector<int> a;
        for(int l:ins[j]){
            s2+=big[l]*big[l];e2+=C2(big[l]);
            if(!big[l]&&can[l]&&freebonus[l]!=j)a.push_back(l);
        }
        int bonus[7]={};
        for(int mask=0;mask<(1<<(int)a.size());++mask){
            auto b=big;for(int i=0;i<(int)a.size();++i)if(mask>>i&1)b[a[i]]=1;
            int m=mh(j,b);for(int t=m;t<=6;++t)bonus[t]=max(bonus[t],__builtin_popcount((unsigned)mask));
        }
        for(int t=0;t<=6;++t){
            // For a positive binary line k-1-3delta <= k-1. Charge 1 on
            // every incident plane except the chosen freebonus plane.
            Vtab[j][t]=-cube(t)+3*s2*t+bonus[t];
            Ptab[j][t]=-C3(t)+e2*t;
        }
    }
}
bool tighten(const Line& b,const Plane& h,Plane& lim){
    for(int l=0;l<28;++l){
        int m=b[l]?b[l]:can[l],s=0;
        for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m)return false;
        for(int j:pen[l])lim[j]=min(lim[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    // 69 is the zero sentinel, for packings with fewer than four demands.
    for(const auto &r:top){
        int rest=12-w[r[0]]-w[r[1]]-w[r[2]]-w[r[3]];
        if(rest<0)return false;
        for(int i:r)if(i>=28&&i<69)lim[i-28]=min(lim[i-28],rest+w[i]);
    }
    for(int j=0;j<41;++j)if(h[j]>lim[j])return false;
    return true;
}
void dfs(Line b,Plane h,Plane lim){
    ++nodes;if((nodes&255)==0&&chrono::steady_clock::now()>until_){timeout_=true;return;}
    if(!close(b,h,lim)){++cf;return;}
    auto [V,P]=score(b,h);
    // Conditional on a nef lift, the closure is nef: top/point witnesses
    // are inherited, star/disjoint costs control [empty,H] and [p,H],
    // and pencil inequalities give [l,E]. Effective difference and two
    // applications of flag nefness give V_closure >= V_lift.
    if(V<1){++vv;return;}
    if(!tighten(b,h,lim)){++cf;return;}
    vector<array<int,3>> choices;int gain=0;
    for(int j=0;j<41;++j){
        int d=Ptab[j][h[j]]-Ptab[j][lim[j]];
        if(d>0){
            int t=h[j]+1;while(Ptab[j][t]>=Ptab[j][h[j]])++t;
            choices.push_back({d,j,t});gain+=d;
        }
    }
    if(P>=gain){++price;return;}
    for(int lam:{10,12,8,14,16,6,18,20,24,30}){
        int bound=cv-lam*(cp+1);
        for(int j=0;j<41;++j){
            int m=-1000000;for(int t=h[j];t<=lim[j];++t)m=max(m,Vtab[j][t]-lam*Ptab[j][t]);
            bound+=m;
        }
        if(bound<1){++price;return;}
    }
    if(obstruction(b,h)){++iv;return;}
    if(P<0){
        ++opened;printf("VERIFY B=%d V=%d P=%d lines",B,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);return;
    }
    sort(choices.rbegin(),choices.rend());
    for(auto [d,j,t0]:choices){
        for(int t=lim[j];t>=t0;--t){
            if(timeout_||opened)return;
            auto next=h,up=lim;next[j]=up[j]=t;dfs(b,next,up);
        }
        lim[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void lines(int i,Plane lim){
    if(timeout_||opened)return;
    if(i==(int)cand.size()){
        if(count_if(big.begin(),big.end(),[](int v){return v>=2;})<=1)return;
        for(int g=0;g<ng;++g){
            int s=0;for(int k=0;k<28&&!s;++k)s=big[autL[g][k]]-big[k];
            if(s<0)return;
        }
        ++supports;Plane h{};for(int j=0;j<41;++j)h[j]=mh(j,big);
        tables(h);dfs(big,h,lim);return;
    }
    int l=cand[i];lines(i+1,lim);
    for(int t=2;t<=maxsmall;++t){
        big[l]=t;auto ub=lim;
        // Exact residual caps from turn 10 are valid with unrestricted
        // unmarked lines, and hence hold for each additional marked pair.
        for(int j=0;j<41;++j)if((H[j]&B)!=B&&(H[j]&L[l])!=L[l])ub[j]=min(ub[j],12-u-t);
        bool ok=true;for(int j=0;j<41;++j)if(mh(j,big)>ub[j]){ok=false;break;}
        if(ok)lines(i+1,ub);
    }
    big[l]=0;
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((H[j]&L[l])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(H[j]&p){
            vector<int>s;for(int l:ins[j])if(p&L[l])s.push_back(l);local[j].push_back(s);
        }
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))local[j].push_back({l,m});
    }
    int nr;if(scanf("%d",&nr)!=1)return 2;top.resize(nr);
    for(auto &r:top)for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    global_=chrono::steady_clock::now()+chrono::seconds(255);
    while(scanf("%d%d%d%d",&B,&u,&maxsmall,&ng)==4){
        for(int g=0;g<ng;++g)for(int &i:autL[g])if(scanf("%d",&i)!=1)return 2;
        ib=find(L,L+28,B)-L;big.fill(0);big[ib]=u;can.fill(1);cap.fill(6);cand.clear();
        for(int l=0;l<28;++l)if(l!=ib){
            bool skew=true;for(int j:pen[l])if((H[j]&B)==B)skew=false;
            if(skew)cand.push_back(l);else if(u==6)can[l]=0;
        }
        supports=nodes=cf=iv=vv=price=opened=0;timeout_=false;
        until_=min(global_,chrono::steady_clock::now()+chrono::seconds(u==6?32:17));
        if(chrono::steady_clock::now()>=until_)timeout_=true;
        lines(0,cap);
        printf("Bmask=%d u=%d secondary_cap=%d canonical_nonbinary_supports=%lld nodes=%lld closure_or_pack=%lld interval=%lld volume=%lld pricing=%lld %s\n",
                B,u,maxsmall,supports,nodes,cf,iv,vv,price,opened?"VERIFY":timeout_?"NOT EXHAUSTED":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
assert max(map(len,packs))==4
data=[*H,*L,len(packs)]
for r in sorted(packs):data.extend(r+(69,)*(4-len(r)))
for u,m in [(6,2),(5,3)]:
    for B in sorted(Bs,key=lambda b:-sum(sub(b,h) for h in H)):
        gr=[g for g in aut if g[B]==B]
        data.extend([B,u,m,len(gr),*(L.index(g[l]) for g in gr for l in L)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

```python
# Height six, unrestricted support. Fix the nonbinary lines and branch only
# on plane changes that can strictly lower P. Complementary packings are
# partitions, not rows of length four: a point interval can have seven demands.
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
# For a specific H, all complementary integral packings on [p,E] are
# dominated by a partition of E-H, filling unused elements e by the line pe.
# On [empty,E], unused singletons have demand zero.
rest=[]
for h in H:
    rows=set()
    for p in [0]+[p for p in pt if h&p]:
        def part(rem,T):
            if not rem:
                rows.add(tuple(sorted(T)));return
            e=rem&-rem
            ss=rem
            while ss:
                if ss&e:
                    s=ss|p
                    if s in flat:part(rem^ss,T+(flat.index(s),))
                    elif not p and ss==e:part(rem^ss,T)
                ss=(ss-1)&rem
        part(255^h,())
    rest.append(sorted(r for r in rows if not any(set(r)<set(s) for s in rows)))
assert all(len(r)<=5 for rows in rest for r in rows)
print("complementary rows",sum(map(len,rest)),"maximum terms besides target",
      max(len(r) for rows in rest for r in rows),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>;
int L[28],H[41],B,ib,u,mx,ng,perm_[64][28],V0,P0,vt[41][7],et[41][7];
Line big,can;Plane caps;
vector<int> pen[28],ins[41],cand;
vector<vector<int>> local[41];
vector<array<int,5>> rest[41];
long long supports,nodes,clcuts,prices,vcuts,icuts,open_;
bool timed;
auto end_=chrono::steady_clock::now(),global_=end_;
int cube(int x){return x*x*x;}
int c2(int x){return x*(x-1)/2;}
int c3(int x){return x*(x-1)*(x-2)/6;}
int minH(int j,const Line& b){
    int h=0;for(auto &z:local[j]){int s=0;for(int l:z)s+=b[l];h=max(h,s);}return h;
}
bool closure(Line& b,Plane& h,const Plane& ub){
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],minH(j,b));if(h[j]>ub[j])return false;}
        bool ch=false;
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(b[l]||!can[l])return false;b[l]=1;ch=true;}
        }
        if(!ch)return true;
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
    for(int j=0;j<41;++j){
        int z=0;
        for(auto r:rest[j]){
            z=max(z,w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]+w[r[4]]);
        }
        lim[j]=min(lim[j],12-z);if(lim[j]<h[j])return false;
    }
    return true;
}
pair<int,int> score(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cube(t);P-=c3(t);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),v=b[l],d=12+(k-1)*v;
        for(int j:pen[l])d-=h[j];
        V+=(k-1)*cube(v)-3*d*v*v;P+=(1-d)*c2(v)+(k-1)*c3(v);
    }
    return {V,P};
}
// Heuristic simplex supplies a proposed dual. The integer comparison alone
// rejects; an incomplete pivot sequence or failed reconstruction prunes nothing.
bool pack(const vector<pair<int,int>>& q,int cash){
    if(cash<0)return true;
    int m=q.size(),n=m+8,bas[8];if(!m||n>=80)return false;
    double a[9][80]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(q[i].first>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-q[i].second;
    for(int step=0;step<110;++step){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double x=a[e][n]/a[e][j];
            if(r<0||x<a[r][n]/a[r][j]-1e-8||
               (fabs(x-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
        }
        if(r<0)return false;double d=a[r][j];
        for(int t=0;t<=n;++t)a[r][t]/=d;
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
        auto [s,h]=q[bas[e]];long long z=max(0LL,llround(100000*a[e][n]));
        val+=z*h;for(int k=0;k<8;++k)if(s>>k&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool obstruction(const Line& b,const Plane& h){
    for(int e=0;e<=8;++e){
        int p=e==8?0:1<<e,w[8]={},cash=12;vector<pair<int,int>> q;
        for(int l=0;l<28;++l)if(b[l]){
            if(!p)q.emplace_back(L[l],b[l]);
            else if(L[l]&p){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
        }
        for(int j=0;j<41;++j)if(h[j]&&(!p||(H[j]&p))){
            int d=h[j];for(int k=0;k<8;++k)if(H[j]>>k&1)d-=w[k];
            if(d>0)q.emplace_back(H[j]&~p,d);
        }
        if(pack(q,cash))return true;
    }
    return false;
}
void tables(const Plane& h){
    int freep[28];V0=1728;P0=165;
    for(int l=0;l<28;++l){
        int k=pen[l].size(),v=big[l],d=12+(k-1)*v;
        V0+=(k-1)*cube(v)-3*d*v*v;P0+=(1-d)*c2(v)+(k-1)*c3(v);
        int j=pen[l][0];for(int f:pen[l])if(h[f]>h[j])j=f;freep[l]=j;
    }
    for(int j=0;j<41;++j){
        int s=0,e=0;vector<int>a;
        for(int l:ins[j]){
            s+=big[l]*big[l];e+=c2(big[l]);
            if(!big[l]&&can[l]&&freep[l]!=j)a.push_back(l);
        }
        int bonus[7]={};
        for(int mask=0;mask<(1<<(int)a.size());++mask){
            auto b=big;for(int i=0;i<(int)a.size();++i)if(mask>>i&1)b[a[i]]=1;
            for(int t=minH(j,b);t<=6;++t)bonus[t]=max(bonus[t],__builtin_popcount((unsigned)mask));
        }
        for(int t=0;t<=6;++t){
            vt[j][t]=-cube(t)+3*s*t+bonus[t];et[j][t]=-c3(t)+e*t;
        }
    }
}
void dfs(Line b,Plane h,Plane ub){
    if(timed||open_)return;
    if((++nodes&255)==0&&chrono::steady_clock::now()>end_){timed=true;return;}
    if(!closure(b,h,ub)){++clcuts;return;}
    auto [V,P]=score(b,h);
    // Conditional on a nef lift, the closure is nef and dominates its volume.
    // The top/point witnesses are inherited in unshifted coordinates. The
    // remaining intervals use the pencil bounds and the star/disjoint costs.
    if(V<1){++vcuts;return;}
    if(!tighten(b,h,ub)){++clcuts;return;}
    array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j){
        int d=et[j][h[j]]-et[j][ub[j]];if(d<=0)continue;
        int t=h[j]+1;while(et[j][t]>=et[j][h[j]])++t;
        opt[n++]={d,j,t};gain+=d;
    }
    if(P>=gain){++prices;return;}
    for(int lam:{10,12,8,14,16,6,18,20,24,30}){
        int upper=V0-lam*(P0+1);
        for(int j=0;j<41;++j){
            int v=-1000000;for(int t=h[j];t<=ub[j];++t)v=max(v,vt[j][t]-lam*et[j][t]);
            upper+=v;
        }
        if(upper<1){++prices;return;}
    }
    if(obstruction(b,h)){++icuts;return;}
    if(P<0){
        ++open_;printf("REQUIRES VERIFICATION B=%d u=%d (V,P)=(%d,%d) L",B,u,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" H");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);return;
    }
    sort(opt.begin(),opt.begin()+n,greater<array<int,3>>());
    for(int k=0;k<n;++k){
        auto [d,j,t0]=opt[k];
        for(int t=ub[j];t>=t0;--t){
            if(timed||open_)return;
            auto next=h,upper=ub;next[j]=upper[j]=t;dfs(b,next,upper);
        }
        ub[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void lines(int i,Plane ub){
    if(timed||open_)return;
    if(i==(int)cand.size()){
        if(count_if(big.begin(),big.end(),[](int j){return j>=2;})<=1)return;
        for(int g=0;g<ng;++g){
            int s=0;for(int k=0;k<28&&!s;++k)s=big[perm_[g][k]]-big[k];
            if(s<0)return;
        }
        ++supports;Plane h{};for(int j=0;j<41;++j)h[j]=minH(j,big);
        tables(h);dfs(big,h,ub);return;
    }
    int l=cand[i];lines(i+1,ub);
    for(int t=2;t<=mx;++t){
        big[l]=t;auto lim=ub;
        for(int j=0;j<41;++j)if(!((H[j]&B)==B)&&((H[j]&L[l])!=L[l]))lim[j]=min(lim[j],12-u-t);
        bool ok=true;for(int j=0;j<41;++j)if(minH(j,big)>lim[j]){ok=false;break;}
        if(ok)lines(i+1,lim);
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
        int n;if(scanf("%d",&n)!=1)return 2;rest[j].resize(n);
        for(auto &r:rest[j])for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    }
    global_=chrono::steady_clock::now()+chrono::seconds(255);
    while(scanf("%d%d%d%d",&B,&u,&mx,&ng)==4){
        for(int g=0;g<ng;++g)for(int &i:perm_[g])if(scanf("%d",&i)!=1)return 2;
        ib=find(L,L+28,B)-L;big.fill(0);big[ib]=u;can.fill(1);caps.fill(6);cand.clear();
        for(int l=0;l<28;++l)if(l!=ib){
            bool skew=true;for(int j:pen[l])if((H[j]&B)==B)skew=false;
            if(skew)cand.push_back(l);else if(u==6)can[l]=0;
        }
        supports=nodes=clcuts=prices=vcuts=icuts=open_=0;
        end_=min(global_,chrono::steady_clock::now()+chrono::seconds(u==6?32:17));
        timed=chrono::steady_clock::now()>=end_;lines(0,caps);
        printf("Bmask=%d u=%d secondary_cap=%d canonical_supports=%lld nodes=%lld closure_or_pack=%lld price=%lld volume=%lld fractional=%lld %s\n",
            B,u,mx,supports,nodes,clcuts,prices,vcuts,icuts,
            open_?"OPEN VECTOR":timed?"NOT EXHAUSTED":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
# In both coordinate vectors, singleton indices are absent; 69 is an
# always-zero sentinel, not a row-length assumption.
data=[*H,*L]
for rows in rest:
    data.append(len(rows))
    for r in rows:data.extend(r+(69,)*(5-len(r)))
for u,m in [(6,2),(5,3)]:
    for B in sorted(Bs,key=lambda b:-sum(sub(b,h) for h in H)):
        gr=[g for g in aut if g[B]==B]
        data.extend([B,u,m,len(gr),*(L.index(g[l]) for g in gr for l in L)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

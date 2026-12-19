```python
# Search tallest heights 7,8,9 with maximum line height >=6. For such a
# line B every tallest plane T contains B: otherwise [empty,E] or [p,E]
# gives b_B+c_T<=12. Enumerate the stabilizer orbits of (T,B). A second
# nonbinary line skew to B has height at most 8-b_B by the established
# sum>=9 exclusions (including the completed (6,3) computation).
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
F=L+H
rows=[]
for h in H:
    rr=set()
    for p in [0]+[p for p in pt if h&p]:
        def part(rem,T):
            if not rem:rr.add(tuple(sorted(T)));return
            e=rem&-rem
            s=rem
            while s:
                if s&e:
                    v=s|p
                    if v in F:part(rem^s,T+(F.index(v),))
                    elif not p and s==e:part(rem^s,T)
                s=(s-1)&rem
        part(255^h,())
    rows.append(sorted(r for r in rr if not any(set(r)<set(s) for s in rr)))
reps=sorted({min((g[t],g[b]) for g in aut) for t in H for b in L if sub(b,t)})
jobs=[(T,B,C,u) for small in (False,True) for C in (7,8,9)
      for u in range(C,5,-1) if (u==6)==small for T,B in reps]
print("incident plane/line orbits",len(reps),"shards",len(jobs),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Line=array<int,28>;using Plane=array<int,41>;
int H[41],L[28],T,B,C,u,it,ib,ng,perm_[64][28],grou[41],v0,p0,vt[41][10],pt[41][10];
Line b0,lc;Plane hc;
vector<int> ins[41],pen[28],cand;vector<vector<int>> pk[41];vector<array<int,5>> rest[41];
long long nodes,ls,supp,frac,price,vo,cl,hit;bool timed;
auto until_=chrono::steady_clock::now(),global_=until_;
int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}int cb(int t){return t*t*t;}
int mh(int j,const Line& b){int m=0;for(auto &r:pk[j]){int s=0;for(int l:r)s+=b[l];m=max(m,s);}return m;}
bool closure(Line& b,Plane& h,const Plane& ub){
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],mh(j,b));if(h[j]>ub[j])return false;}
        bool ch=false;
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(b[l]||!lc[l])return false;b[l]=1;ch=true;}
        }
        if(!ch)return true;
    }
}
bool tighten(const Line& b,const Plane& h,Plane& ub){
    for(int l=0;l<28;++l){
        int m=b[l]?b[l]:min(1,lc[l]),s=0;
        for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m)return false;
        for(int j:pen[l])ub[j]=min(ub[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    for(int j=0;j<41;++j){
        int z=0;for(auto &r:rest[j])z=max(z,w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]+w[r[4]]);
        ub[j]=min(ub[j],12-z);if(ub[j]<h[j])return false;
    }
    return true;
}
pair<int,int> score(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cb(t);P-=c3(t);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),v=b[l],d=12+(k-1)*v;
        for(int j:pen[l])d-=h[j];
        V+=(k-1)*cb(v)-3*d*v*v;P+=(1-d)*c2(v)+(k-1)*c3(v);
    }
    return {V,P};
}
bool pack(const vector<pair<int,int>>& q,int cash){
    if(cash<0)return true;
    int m=q.size(),n=m+8,bas[8];if(!m||n>=80)return false;
    double a[9][80]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(q[i].first>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-q[i].second;
    for(int it=0;it<110;++it){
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
        int p=e==8?0:(1<<e),w[8]={},cash=12;vector<pair<int,int>> q;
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
    int freep[28];v0=1728;p0=165;
    for(int l=0;l<28;++l){
        int k=pen[l].size(),v=b0[l],d=12+(k-1)*v;
        v0+=(k-1)*cb(v)-3*d*v*v;p0+=(1-d)*c2(v)+(k-1)*c3(v);
        int j=pen[l][0];for(int f:pen[l])if(h[f]>h[j])j=f;freep[l]=j;
    }
    for(int j=0;j<41;++j){
        int s=0,e=0;vector<int>a;
        for(int l:ins[j]){
            s+=b0[l]*b0[l];e+=c2(b0[l]);
            if(!b0[l]&&lc[l]&&freep[l]!=j)a.push_back(l);
        }
        int bonus[10]={};
        for(int mask=0;mask<(1<<(int)a.size());++mask){
            auto b=b0;for(int i=0;i<(int)a.size();++i)if(mask>>i&1)b[a[i]]=1;
            for(int t=mh(j,b);t<=C;++t)bonus[t]=max(bonus[t],__builtin_popcount((unsigned)mask));
        }
        for(int t=0;t<=C;++t){
            vt[j][t]=-cb(t)+3*s*t+bonus[t];pt[j][t]=-c3(t)+e*t;
        }
    }
}
// The off-T pencils of ALL inside lines are disjoint. Optimize the
// additive upper bound on V-lambda(P+1) jointly on each of them.
int bound(int lam,const Line& b,const Plane& h,const Plane& ub){
    int z=v0-lam*(p0+1),f[41][10];
    for(int j=0;j<41;++j){
        int m=-1000000;for(int t=h[j];t<=ub[j];++t)m=max(m,f[j][t]=vt[j][t]-lam*pt[j][t]);
        if(grou[j]<0)z+=m;
    }
    for(int l:ins[it]){
        int m=b[l]?b[l]:min(1,lc[l]),room=12-C;
        // c_j>=b_l, sum_{j!=T}(c_j-b_l)<=12-C. When b_l is
        // unknown binary, use max(0,c_j-m); this remains necessary.
        for(int j:pen[l])if(j!=it)room-=max(0,h[j]-m);
        if(room<0)return -1000000;
        int dp[13]={};
        for(int j:pen[l])if(j!=it){
            for(int x=room;x>=0;--x){
                int y=-1000000;
                for(int t=h[j];t<=ub[j];++t){
                    int w=max(0,t-m)-max(0,h[j]-m);if(w>x)break;
                    y=max(y,dp[x-w]+f[j][t]);
                }
                dp[x]=y;
            }
        }
        z+=dp[room];
    }
    return z;
}
void dfs(Line b,Plane h,Plane ub){
    if(timed||hit)return;
    if((++nodes&255)==0&&chrono::steady_clock::now()>until_){timed=true;return;}
    if(!closure(b,h,ub)){++cl;return;}
    auto [V,P]=score(b,h);
    if(V<1){++vo;return;}
    if(!tighten(b,h,ub)){++cl;return;}
    array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j){
        int d=pt[j][h[j]]-pt[j][ub[j]];if(d<=0)continue;
        int t=h[j]+1;while(pt[j][t]>=pt[j][h[j]])++t;
        opt[n++]={d,j,t};gain+=d;
    }
    if(P>=gain){++price;return;}
    for(int lam:{10,12,8,14,16,6,18,20,24,30,40})
        if(bound(lam,b,h,ub)<1){++price;return;}
    if(obstruction(b,h)){++frac;return;}
    if(P<0){
        ++hit;printf("VERIFY T=%d B=%d C=%d u=%d (V,P)=(%d,%d) L",T,B,C,u,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" H");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);return;
    }
    sort(opt.begin(),opt.begin()+n,greater<array<int,3>>());
    for(int k=0;k<n;++k){
        auto [d,j,t0]=opt[k];
        for(int t=ub[j];t>=t0;--t){
            if(timed||hit)return;auto hh=h,lim=ub;hh[j]=lim[j]=t;dfs(b,hh,lim);
        }
        ub[j]=t0-1;gain-=d;if(P>=gain)break;
    }
}
void lines(int i,Plane h){
    if(timed||hit)return;
    if((++ls&511)==0&&chrono::steady_clock::now()>until_){timed=true;return;}
    if(i==(int)cand.size()){
        for(int g=0;g<ng;++g){
            int s=0;for(int k=0;k<28&&!s;++k)s=b0[perm_[g][k]]-b0[k];if(s<0)return;
        }
        ++supp;auto b=b0;auto ub=hc;
        if(!closure(b,h,ub)||!tighten(b,h,ub)){++cl;return;}
        tables(h);dfs(b,h,ub);return;
    }
    int l=cand[i];lines(i+1,h);
    for(int v=2;v<=lc[l];++v){
        b0[l]=v;auto hh=h;bool ok=true;
        for(int j:pen[l]){
            hh[j]=max(hh[j],mh(j,b0));if(hh[j]>hc[j]){ok=false;break;}
        }
        if(ok)for(int f:ins[it]){
            int m=b0[f]?b0[f]:lc[f],s=0;
            for(int j:pen[f])if(j!=it)s+=max(0,hh[j]-m);
            if(s>12-C){ok=false;break;}
        }
        if(ok)for(int p=1;p<256;p*=2)if(p&T){
            int s=0;for(int k=0;k<28;++k)if((L[k]&p)&&((L[k]&T)!=L[k]))s+=b0[k];
            if(s>12-C){ok=false;break;}
        }
        if(ok)lines(i+1,hh);
    }
    b0[l]=0;
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((H[j]&L[l])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(H[j]&p){
            vector<int>s;for(int l:ins[j])if(p&L[l])s.push_back(l);pk[j].push_back(s);}
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))pk[j].push_back({l,m});
        int n;if(scanf("%d",&n)!=1)return 2;rest[j].resize(n);
        for(auto &r:rest[j])for(int &x:r)if(scanf("%d",&x)!=1)return 2;
    }
    global_=chrono::steady_clock::now()+chrono::seconds(255);
    map<pair<int,int>,array<long long,5>> counts;
    while(scanf("%d%d%d%d%d",&T,&B,&C,&u,&ng)==5){
        for(int g=0;g<ng;++g)for(int &i:perm_[g])if(scanf("%d",&i)!=1)return 2;
        ib=find(L,L+28,B)-L;it=find(H,H+41,T)-H;b0.fill(0);b0[ib]=u;lc.fill(u);hc.fill(C);
        cand.clear();Plane h{};h[it]=C;
        for(int l=0;l<28;++l)if(l!=ib){
            if((L[l]&T)!=L[l])lc[l]=min(lc[l],12-C);
            bool skew=true;for(int j:pen[l])if((H[j]&B)==B)skew=false;
            if(skew)lc[l]=min(lc[l],max(1,8-u));else lc[l]=min(lc[l],C-u);
            if(lc[l]>=2)cand.push_back(l);
        }
        for(int j=0;j<41;++j){
            grou[j]=-1;
            if(j!=it)for(int l:ins[it])if((H[j]&L[l])==L[l])grou[j]=l;
            if(j!=it)hc[j]=min(hc[j],12-C+(grou[j]<0?0:lc[grou[j]]));
            if((H[j]&B)!=B)hc[j]=min(hc[j],12-u);
            h[j]=max(h[j],mh(j,b0));
        }
        auto &cnt=counts[{C,u}];nodes=ls=supp=cl=frac=price=vo=hit=0;
        until_=min(global_,chrono::steady_clock::now()+chrono::milliseconds(u>=7?1400:3500));
        timed=chrono::steady_clock::now()>=until_;lines(0,h);
        cnt[hit?2:timed?1:0]++;cnt[3]+=nodes;cnt[4]+=supp;
        if(timed&&ls)printf("PARTIAL C=%d u=%d Tmask=%d Bmask=%d supports=%lld nodes=%lld\n",C,u,T,B,supp,nodes);
        if(hit)break;
    }
    for(auto &q:counts){
        auto c=q.second;printf("C=%d u=%d exact=%lld incomplete_or_unrun=%lld hits_to_verify=%lld nodes=%lld supports=%lld\n",
            q.first.first,q.first.second,c[0],c[1],c[2],c[3],c[4]);}
}
'''
data=[*H,*L]
for rs in rows:
    data.append(len(rs))
    for r in rs:data.extend(r+(69,)*(5-len(r)))
for T,B,C,u in jobs:
    gr=[g for g in aut if g[T]==T and g[B]==B]
    data.extend([T,B,C,u,len(gr),*(L.index(g[l]) for g in gr for l in L)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

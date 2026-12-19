```python
# Search all 19 ordered (6,3) skew-pair orbits simultaneously over tallest
# heights 6 through 9. Both marked pencils are now variable. No restrictions
# on the number, position, or support of the other positive lines.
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
rest=[]
for h in H:
    rows=set()
    for p in [0]+[p for p in pt if h&p]:
        def part(rem,T):
            if not rem:
                rows.add(tuple(sorted(T)));return
            e=rem&-rem
            s=rem
            while s:
                if s&e:
                    v=s|p
                    if v in F:part(rem^s,T+(F.index(v),))
                    elif not p and s==e:part(rem^s,T)
                s=(s-1)&rem
        part(255^h,())
    rest.append(sorted(r for r in rows if not any(set(r)<set(s) for s in rows)))
Bs=sorted({min(g[l] for g in aut) for l in L})
jobs=[]
for B in Bs:
    gr=[g for g in aut if g[B]==B]
    skew=[a for a in L if not any(sub(a|B,h) for h in H)]
    for A in sorted({min(g[a] for g in gr) for a in skew}):
        jobs.append((B,A,[g for g in gr if g[A]==A]))
jobs.sort(key=lambda q:(sum(sub(q[0],h) for h in H)+sum(sub(q[1],h) for h in H),-len(q[2])))
# Verify the residual plane caps by explicit sums of valid interval rows.
# For H meeting one marked line at p, lift the disjoint line to cl(line+p).
# If that meets H along a line l, use [l,E] and its three separate planes.
# The same pencil proof works when H meets both marks; then l joins the
# two intersection points. Generate instead all needed caps by exact
# propagation, so no geometric lemma is needed by the search.
from collections import Counter
flat=[0]+pt+L+H+[255]
ix={s:i for i,s in enumerate(flat)}
rows=set()
for U in flat:
    for G in flat:
        if U==G or not sub(U,G):continue
        mid=[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(at,m,ss):
            if ss:
                d=Counter(ix[s] for s in ss)
                d[ix[G]]-=1;d[ix[U]]-=len(ss)-1
                rows.add(tuple(sorted((i,x) for i,x in d.items() if x)))
            for j in range(at,len(mid)):
                s=mid[j]&~U
                if not s&m:gen(j+1,m|s,ss+(mid[j],))
        gen(0,0,())
        rows.add(((ix[U],1),(ix[G],-1)))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>; using All=array<int,79>;
int L[28],H[41],B,A,ib,ia,ng,perm_[64][28],V0,P0,vt[41][10],et[41][10],group_[41];
Line big,lc;Plane caps;
vector<int> pen[28],ins[41],cand;
vector<vector<int>> local[41];
vector<array<int,5>> rest[41];
vector<vector<pair<int,int>>> row;
vector<int> inc[79];
long long supports,nodes,clcuts,prices,vcuts,icuts,open_,linevis;
bool timed;
auto end_=chrono::steady_clock::now(),global_=end_;
int cube(int x){return x*x*x;}
int c2(int x){return x*(x-1)/2;}
int c3(int x){return x*(x-1)*(x-2)/6;}
bool prop(All lo,All hi){
    vector<int> q(row.size());vector<char> in(row.size(),1);
    for(int r=0;r<(int)q.size();++r)q[r]=r;
    while(!q.empty()){
        int r=q.back();q.pop_back();in[r]=0;
        int s=0;for(auto [i,c]:row[r])s-=c*(c>0?lo[i]:hi[i]);if(s<0)return false;
        for(auto [i,c]:row[r]){
            bool ch=false;
            if(c>0&&hi[i]>lo[i]+s/c){hi[i]=lo[i]+s/c;ch=true;}
            if(c<0&&lo[i]<hi[i]-s/(-c)){lo[i]=hi[i]-s/(-c);ch=true;}
            if(ch)for(int z:inc[i])if(!in[z]){q.push_back(z);in[z]=1;}
        }
    }
    return true;
}
int minH(int j,const Line& b){
    int h=0;for(auto &z:local[j]){int s=0;for(int l:z)s+=b[l];h=max(h,s);}return h;
}
bool closure(Line& b,Plane& h,const Plane& ub){
    for(;;){
        for(int j=0;j<41;++j){h[j]=max(h[j],minH(j,b));if(h[j]>ub[j])return false;}
        bool ch=false;
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){if(b[l]||lc[l]<1)return false;b[l]=1;ch=true;}
        }
        if(!ch)return true;
    }
}
bool tighten(const Line& b,const Plane& h,Plane& lim){
    for(int l=0;l<28;++l){
        int m=b[l]?b[l]:min(1,lc[l]),s=0;
        for(int j:pen[l])s+=max(0,h[j]-m);
        if(s>12-m)return false;
        for(int j:pen[l])lim[j]=min(lim[j],12-s+max(0,h[j]-m));
    }
    int w[70]={};copy(b.begin(),b.end(),w);copy(h.begin(),h.end(),w+28);
    for(int j=0;j<41;++j){
        int z=0;for(auto &r:rest[j])z=max(z,w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]+w[r[4]]);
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
            if(!big[l]&&lc[l]&&freep[l]!=j)a.push_back(l);
        }
        int bonus[10]={};
        for(int mask=0;mask<(1<<(int)a.size());++mask){
            auto b=big;for(int i=0;i<(int)a.size();++i)if(mask>>i&1)b[a[i]]=1;
            for(int t=minH(j,b);t<=9;++t)bonus[t]=max(bonus[t],__builtin_popcount((unsigned)mask));
        }
        for(int t=0;t<=9;++t){
            vt[j][t]=-cube(t)+3*s*t+bonus[t];et[j][t]=-c3(t)+e*t;
        }
    }
}
// Refine ordinary additive pricing by solving BOTH marked-pencil
// knapsacks exactly. The pencils are disjoint as sets of planes.
int kprice(int lam,const Plane& h,const Plane& ub){
    int upper=V0-lam*(P0+1),f[41][10];
    for(int j=0;j<41;++j){
        int z=-1000000;for(int t=h[j];t<=ub[j];++t)z=max(z,f[j][t]=vt[j][t]-lam*et[j][t]);
        if(!group_[j])upper+=z;
    }
    for(int l:{ib,ia}){
        int room=12+((int)pen[l].size()-1)*big[l];
        for(int j:pen[l])room-=h[j];
        if(room<0)return -1000000;
        int dp[13]={};
        for(int j:pen[l])for(int left=room;left>=0;--left){
            int z=-1000000;
            for(int k=0;k<=left&&h[j]+k<=ub[j];++k)z=max(z,dp[left-k]+f[j][h[j]+k]);
            dp[left]=z;
        }
        upper+=dp[room];
    }
    return upper;
}
void dfs(Line b,Plane h,Plane ub){
    if(timed||open_)return;
    if((++nodes&255)==0&&chrono::steady_clock::now()>end_){timed=true;return;}
    if(!closure(b,h,ub)){++clcuts;return;}
    auto [V,P]=score(b,h);
    if(V<1){++vcuts;return;}
    if(!tighten(b,h,ub)){++clcuts;return;}
    array<array<int,3>,41> opt;int n=0,gain=0;
    for(int j=0;j<41;++j){
        int d=et[j][h[j]]-et[j][ub[j]];if(d<=0)continue;
        int t=h[j]+1;while(et[j][t]>=et[j][h[j]])++t;
        opt[n++]={d,j,t};gain+=d;
    }
    if(P>=gain){++prices;return;}
    for(int lam:{10,12,8,14,16,6,18,20,24,30,40})
        if(kprice(lam,h,ub)<1){++prices;return;}
    if(obstruction(b,h)){++icuts;return;}
    if(P<0){
        ++open_;printf("VERIFY B=%d A=%d (V,P)=(%d,%d) L",B,A,V,P);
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
void lines(int i,Plane h){
    if(timed||open_)return;
    if((++linevis&511)==0&&chrono::steady_clock::now()>end_){timed=true;return;}
    if(i==(int)cand.size()){
        for(int g=0;g<ng;++g){
            int s=0;for(int k=0;k<28&&!s;++k)s=big[perm_[g][k]]-big[k];
            if(s<0)return;
        }
        ++supports;auto b=big;auto ub=caps;
        if(!closure(b,h,ub)||!tighten(b,h,ub)){++clcuts;return;}
        tables(h);dfs(b,h,ub);return;
    }
    int l=cand[i];lines(i+1,h);
    for(int t=2;t<=lc[l];++t){
        big[l]=t;auto hh=h;bool ok=true;
        for(int j:pen[l])if((hh[j]=minH(j,big))>caps[j]){ok=false;break;}
        if(ok)for(int f:{ia,ib}){
            int s=0;for(int j:pen[f])s+=hh[j];
            if(s>12+((int)pen[f].size()-1)*big[f])ok=false;
        }
        if(ok)lines(i+1,hh);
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
    int nr;if(scanf("%d",&nr)!=1)return 2;row.resize(nr);
    for(int r=0;r<nr;++r){
        int k;if(scanf("%d",&k)!=1)return 2;
        while(k--){int i,c;if(scanf("%d%d",&i,&c)!=2)return 2;row[r].emplace_back(i,c);inc[i].push_back(r);}
    }
    global_=chrono::steady_clock::now()+chrono::seconds(256);
    while(scanf("%d%d%d",&B,&A,&ng)==3){
        for(int g=0;g<ng;++g)for(int &i:perm_[g])if(scanf("%d",&i)!=1)return 2;
        ib=find(L,L+28,B)-L;ia=find(L,L+28,A)-L;big.fill(0);big[ib]=6;big[ia]=3;
        All lb{},ub{};ub.fill(9);for(int i=0;i<9;++i)ub[i]=0;lb[78]=ub[78]=12;
        lb[9+ib]=ub[9+ib]=6;lb[9+ia]=ub[9+ia]=3;
        cand.clear();Plane h{};
        for(int j=0;j<69;++j){
            int cap=ub[9+j];
            while(cap>lb[9+j]){
                auto w=lb;w[9+j]=cap;if(prop(w,ub))break;--cap;
            }
            if(j<28){lc[j]=cap;if(j!=ib&&j!=ia&&cap>=2)cand.push_back(j);}
            else caps[j-28]=cap;
        }
        for(int j=0;j<41;++j){group_[j]=((H[j]&B)==B)||((H[j]&A)==A);h[j]=minH(j,big);}
        int unmarked=0;for(int l:cand)unmarked=max(unmarked,lc[l]);
        supports=nodes=clcuts=prices=vcuts=icuts=open_=linevis=0;
        end_=min(global_,chrono::steady_clock::now()+chrono::seconds(12));
        timed=chrono::steady_clock::now()>=end_;lines(0,h);
        printf("Bmask=%d Amask=%d max_other_line=%d supports=%lld nodes=%lld closure=%lld price=%lld volume=%lld fractional=%lld %s\n",
            B,A,unmarked,supports,nodes,clcuts,prices,vcuts,icuts,
            open_?"OPEN VECTOR":timed?"NOT EXHAUSTED":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
data=[*H,*L]
for rs in rest:
    data.append(len(rs))
    for r in rs:data.extend(r+(69,)*(5-len(r)))
data.append(len(rows))
for r in sorted(rows):data.extend([len(r),*(x for t in r for x in t)])
for B,A,gr in jobs:data.extend([B,A,len(gr),*(L.index(g[l]) for g in gr for l in L)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

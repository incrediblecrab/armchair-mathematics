```python
# Exact canonical reduction for (6,3) at tallest height 6. Do not prescribe
# the number of additional height-2/3 lines. Enumerate their supports first.
# On a plane outside both marked pencils, c<=3 (certified in turn 10).
# Such a plane can contain at most one nonbinary line. If that line has
# height 2, raising c from 2 to 3 changes P by C2(2)-C2(2)=0. If it has
# height 3, c is forced. Otherwise c contributes to P only at c=3.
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
jobs=[]
for B in Bs:
    gr=[g for g in aut if g[B]==B]
    skew=[a for a in L if not any(sub(a|B,h) for h in H)]
    for A in sorted({min(g[a] for g in gr) for a in skew}):
        jobs.append((B,A))
# Try smaller pencils first; impose symmetry only on the line pair itself.
jobs.sort(key=lambda z:(sum(sub(z[1],h) for h in H),sum(sub(z[0],h) for h in H),z))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>;
int H[41],L[28],B,A,ib,ia;
Line big{},can{};
Plane cap{};
vector<int> ins[41],pen[28],cand,ap;
vector<vector<int>> star[41];
vector<pair<int,int>> dis[41];
unsigned long long nb,np,poss,dfsct,ccut,vcut,icut,openct;
bool timed;
auto until_=chrono::steady_clock::now(),global_=until_;
int C2(int j){return j*(j-1)/2;}
int C3(int j){return j*(j-1)*(j-2)/6;}
int cube(int j){return j*j*j;}

// Exact local [empty,H] feasibility does not require an LP here: each
// b_ij is an edge demand on <=4 vertices. Extreme fractional matchings are
// disjoint edges and vertex-disjoint odd cycles with weight 1/2. With <=4
// vertices the only odd cycle is a triangle, already bounded by the maximum
// incident star (the largest two triangle demands sum to >= half its total).
// Thus max(stars, disjoint edge pairs) is the exact minimum integral h_H
// satisfying both [empty,H] and all [p,H].
int minH(int j,const Line& b){
    int t=0;
    for(const auto& z:star[j]){int s=0;for(int l:z)s+=b[l];t=max(t,s);}
    for(auto [l,m]:dis[j])t=max(t,b[l]+b[m]);
    return t;
}
bool closure(Line& b,Plane& h,const Plane& ub){
    bool ch=true;
    while(ch){
        ch=false;
        for(int j=0;j<41;++j){
            int t=minH(j,b);if(t>ub[j])return false;
            if(t>h[j]){h[j]=t;ch=true;}
        }
        for(int l=0;l<28;++l){
            int s=0;for(int j:pen[l])s+=h[j];
            if(s<=12+((int)pen[l].size()-1)*b[l])continue;
            if(b[l]||!can[l])return false;
            b[l]=1;ch=true;
        }
    }
    return true;
}
pair<int,int> scores(const Line& b,const Plane& h){
    int V=1728,P=165;
    for(int t:h){V-=cube(t);P-=C3(t);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),j=b[l],d=12+(k-1)*j;
        for(int f:pen[l])d-=h[f];
        V+=(k-1)*cube(j)-3*d*j*j;
        P+=(1-d)*C2(j)+(k-1)*C3(j);
    }
    return {V,P};
}
// Return 1 only for a verified rational obstruction, 0 only for a verified
// cover (the weights can be augmented to equality), and 2 otherwise.
int cover(const vector<pair<int,int>>& q,int cash){
    if(cash<0)return 1;
    int m=q.size(),n=m+8,bas[8]; if(!m)return 0;
    if(n>=84)return 2;
    double a[9][84]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(q[i].first>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-q[i].second;
    for(int k=0;k<150;++k){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double x=a[e][n]/a[e][j];
            if(r<0||x<a[r][n]/a[r][j]-1e-8||
               (__builtin_fabs(x-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
        }
        if(r<0)return 2;
        double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
        for(int e=0;e<9;++e)if(e!=r){
            double f=a[e][j];if(__builtin_fabs(f)<1e-13)continue;
            for(int t=0;t<=n;++t)a[e][t]-=f*a[r][t];
        }
        bas[r]=j;
    }
    if(a[8][n]>cash+1e-8){
        long long val=0,load[8]={};
        for(int e=0;e<8;++e)if(bas[e]<m){
            if(!(__builtin_fabs(a[e][n])<2))return 2;
            auto [s,h]=q[bas[e]];
            long long z=max(0LL,(long long)__builtin_llround(100000*a[e][n]));
            val+=z*h;for(int k=0;k<8;++k)if(s>>k&1)load[k]+=z;
        }
        if(val>cash*(*max_element(load,load+8)))return 1;
    }
    for(int d:{1,2,3,4,5,6,7,8,12,24,60,420,2520}){
        int w[8]={},sum=0;bool ok=true;
        for(int e=0;e<8;++e){
            if(!(__builtin_fabs(a[8][m+e])<1000))return 2;
            sum+=(w[e]=max(0,(int)__builtin_llround(d*a[8][m+e])));
        }
        if(sum>cash*d)continue;
        for(auto [s,h]:q){
            int z=0;for(int e=0;e<8;++e)if(s>>e&1)z+=w[e];
            if(z<h*d){ok=false;break;}
        }
        if(ok)return 0;
    }
    return 2;
}
int intervals(const Line& b,const Plane& h){
    bool unk=false;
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
        int st=cover(q,cash);if(st==1)return 1;unk|=st==2;
    }
    return unk?2:0;
}
bool stop(){
    if(chrono::steady_clock::now()>until_)timed=true;
    return timed||openct>0;
}
// For fixed nonbinary lines and fixed A-pencil, closure gives the least
// possible heights above the imposed height-3 events. Every actual lift
// dominates this closure coordinatewise. If the lift is nef, its top/point
// witnesses also work for the closure (unshifted weight formulation).
// Closure ensures all other intervals are nef. D_closure-D_lift is then
// effective, so V_closure >= V_lift by mixed nef intersections with x_F.
// This permits the volume cut only after nefness of closure is certified,
// or conditionally on existence of a nef lift, which implies that nefness.
void planeDFS(Line b,Plane h,const Plane& ub,const vector<int>& freep,int at){
    ++dfsct;if((dfsct&255)==0&&stop())return;
    if(!closure(b,h,ub)){++ccut;return;}
    auto [V,P]=scores(b,h);
    if(V<=0){++vcut;return;}
    // Each as-yet-unselected free plane can lower P by only 1, all other
    // off-pencil changes by zero. Earlier skipped planes that closure may
    // force are handled by the include branch for their true height.
    int avail=0;for(int i=at;i<(int)freep.size();++i)avail+=h[freep[i]]<3;
    if(P>=avail)return;
    int st=intervals(b,h);
    if(st==1){++icut;return;}
    if(P<0){
        ++openct;printf("CHECK B=%d A=%d intervalstatus=%d V=%d P=%d lines",B,A,st,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);return;
    }
    Plane lim=ub;
    for(int i=at;i<(int)freep.size();++i){
        if(timed||openct)return;
        int j=freep[i];if(h[j]==3)continue;
        auto next=h;next[j]=3;
        planeDFS(b,next,lim,freep,i+1);
        lim[j]=2;
        if(--avail<=P)break;
    }
}
void apDFS(int k,Plane& h,const vector<int>& freep){
    if(timed||openct)return;
    if(k==(int)ap.size()){
        ++np;if((np&127)==0&&stop())return;
        if(scores(big,h).second>=(int)freep.size())return;
        ++poss;Plane lim=cap;for(int j:ap)lim[j]=h[j];
        planeDFS(big,h,lim,freep,0);return;
    }
    int j=ap[k],old=h[j],total=0;for(int f:ap)total+=h[f];
    int mx=min(6,old+12+((int)ap.size()-1)*3-total);
    for(int t=old;t<=mx;++t){h[j]=t;apDFS(k+1,h,freep);}
    h[j]=old;
}
void lineDFS(int i){
    if(timed||openct)return;
    if(i==(int)cand.size()){
        ++nb;Plane h{};vector<int> f;
        for(int j=0;j<41;++j){
            h[j]=minH(j,big);
            if(!h[j]&&cap[j]==3)f.push_back(j);
        }
        apDFS(0,h,f);return;
    }
    int l=cand[i];lineDFS(i+1);
    for(int t=2;t<=3;++t){
        big[l]=t;bool ok=true;
        for(int j:pen[l])if(minH(j,big)>cap[j]){ok=false;break;}
        if(ok)lineDFS(i+1);
    }
    big[l]=0;
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((H[j]&L[l])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(H[j]&p){
            vector<int>s;for(int l:ins[j])if(p&L[l])s.push_back(l);star[j].push_back(s);
        }
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[l]&L[m]))dis[j].emplace_back(l,m);
    }
    global_=chrono::steady_clock::now()+chrono::seconds(254);
    while(scanf("%d%d",&B,&A)==2){
        ib=find(L,L+28,B)-L;ia=find(L,L+28,A)-L;
        big.fill(0);big[ib]=6;big[ia]=3;can.fill(1);ap.clear();cand.clear();
        for(int j=0;j<41;++j){
            bool pb=(H[j]&B)==B,pa=(H[j]&A)==A;cap[j]=pa||pb?6:3;
            if(pb)for(int l:ins[j])can[l]=0;if(pa)ap.push_back(j);
        }
        for(int l=0;l<28;++l)if(can[l]&&l!=ia)cand.push_back(l);
        nb=np=poss=dfsct=ccut=vcut=icut=openct=0;timed=false;
        until_=min(global_,chrono::steady_clock::now()+chrono::seconds(12));
        lineDFS(0);
        printf("Bmask=%d Amask=%d nonbinary_patterns=%llu pencil_profiles=%llu Euler_pass=%llu event_nodes=%llu closure=%llu volume=%llu interval=%llu %s\n",
                B,A,nb,np,poss,dfsct,ccut,vcut,icut,openct?"VERIFY":timed?"OPEN-TIME":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
data=[*H,*L,*(v for z in jobs for v in z)]
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

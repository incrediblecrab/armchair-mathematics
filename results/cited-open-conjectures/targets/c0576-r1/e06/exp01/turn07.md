```python
# Height six: sharpen the binary-line projection, then measure how much of
# the next (two nonbinary lines) branch can be eliminated before any LP.
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
import tempfile, pathlib, subprocess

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
name=lambda s:''.join(str(i+1) for i in range(8) if s>>i&1)
def prefixes(V,P):
    def rec(t,v,p,ss):
        if p<=0:yield ss;return
        if t<3 or (t**3-6)*p>v*comb(t,3):return
        if v>=t**3-6:yield from rec(t,v-t**3+6,p-comb(t,3),ss+(t,))
        yield from rec(t-1,v,p,ss)
    return list(rec(6,V-1,P+1,()))

# If b_l=1, charge each low off-pencil H containing l exactly c_H units
# of its cube. At c=1 there is at most one positive line; at c=2 there
# are at most four, since each point in H has incident height sum <=2.
# Thus the charge never exceeds c_H^3. With A_l=sum(retained c_H),
# the remaining line contribution is exactly A_l-12-2*delta_l.
# Hence U=V_base-sum(retained off cubes)+sum_l max(0,A_l-12) bounds V.
# Adding any omitted high plane t>=3 decreases U by at least t^3-6t>0.
# For u=6 the only eligible binary lines are outside every marked pencil plane.
src=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
struct Edge{int mask,h;};
int H[41],L[28],B,orb[41],ht[41],idx[8][41],A[28],cnt[28],allow_[28];
vector<int> lines[41],off,seq;
unsigned long long keyp[8],nodes,volcuts,pointcuts,emptycuts,alive;
unordered_map<unsigned long long,bool> memo[8];
bool reject(const vector<Edge>& v,int cash){
    int m=v.size(),n=m+8,bas[8];double a[9][62]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(v[i].mask>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].h;
    for(int step=0;step<110;++step){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double q=a[e][n]/a[e][j];
            if(r<0||q<a[r][n]/a[r][j]-1e-8||
              (fabs(q-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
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
        auto edge=v[bas[e]];
        if(!(fabs(a[e][n])<2))return false;
        long long z=max(0LL,llround(100000*a[e][n]));
        val+=z*edge.h;
        for(int k=0;k<8;++k)if((edge.mask>>k)&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool bad(int e){
    int p=e==8?0:1<<e;
    if(p){auto it=memo[e].find(keyp[e]);if(it!=memo[e].end())return it->second;}
    vector<Edge> v;
    if(!p)v.push_back({B,6});
    for(int j=0;j<41;++j)if(ht[j]&&(!p||(H[j]&p))){
        if((H[j]&B)==B&&(!p||(p&B)))continue;
        v.push_back({H[j]&~p,ht[j]});
    }
    bool ans=reject(v,(p&B)?6:12);
    if(p)memo[e][keyp[e]]=ans;return ans;
}
void dfs(int depth,int from,int V){
    ++nodes;
    // Bound the improvement in max(0,A_l-12) from all future additions.
    int upper=V;
    for(int l=0;l<28;++l)if(allow_[l])upper+=max(0,A[l]-12);
    for(int i=depth;i<(int)seq.size();++i)upper-=seq[i]*seq[i]*seq[i]-6*seq[i];
    if(upper<1){++volcuts;return;}
    if(depth==(int)seq.size()){
        ++alive;
        if(alive==1){
            printf("RELAXED SURVIVOR B=%d Vupper=%d",B,upper);
            for(int j:off)if(ht[j])printf(" %d:%d",H[j],ht[j]);
            puts("");fflush(stdout);
        }
        return;
    }
    int t=seq[depth];
    for(int ix=from;ix<(int)off.size();++ix){
        int j=off[ix];if(ht[j]||(!depth&&orb[j]!=H[j]))continue;
        bool fail=false;
        for(int l:lines[j]){
            // Truncating the pencil demands at the largest possible line
            // height gives a necessary budget, even for unassigned lines.
            if(A[l]+t-(cnt[l]+1)*allow_[l]>12-allow_[l]){fail=true;break;}
        }
        if(fail)continue;
        ht[j]=t;
        for(int l:lines[j]){A[l]+=t;++cnt[l];}
        for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]|=(unsigned long long)t<<(3*idx[e][j]);
        for(int e=0;e<8;++e)if((H[j]>>e&1)&&bad(e)){fail=true;++pointcuts;break;}
        if(!fail&&depth>=2&&bad(8)){fail=true;++emptycuts;}
        if(!fail)dfs(depth+1,depth+1<(int)seq.size()&&seq[depth+1]==t?ix+1:0,V-t*t*t);
        for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]^=(unsigned long long)t<<(3*idx[e][j]);
        for(int l:lines[j]){A[l]-=t;--cnt[l];}
        ht[j]=0;
    }
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j)for(int l=0;l<28;++l)
        if((H[j]&L[l])==L[l])lines[j].push_back(l);
    int n;if(scanf("%d",&n)!=1)return 2;vector<vector<int>> seqs(n);
    for(auto &s:seqs){int k;if(scanf("%d",&k)!=1)return 2;s.resize(k);
        for(int &v:s)if(scanf("%d",&v)!=1)return 2;}
    while(scanf("%d",&B)==1){
        for(int &o:orb)if(scanf("%d",&o)!=1)return 2;
        off.clear();fill(A,A+28,0);fill(cnt,cnt+28,0);fill(allow_,allow_+28,1);
        for(int j=0;j<41;++j){
            ht[j]=((H[j]&B)==B)?6:0;
            if(!ht[j])off.push_back(j);else for(int l:lines[j]){
                A[l]+=6;++cnt[l];allow_[l]=0;
            }
        }
        for(int e=0;e<8;++e){int k=0;keyp[e]=0;memo[e].clear();
            for(int j:off)if(H[j]>>e&1)idx[e][j]=k++;
            if(k>21)return 2;
        }
        alive=pointcuts=emptycuts=volcuts=nodes=0;
        for(auto s:seqs){seq=s;dfs(0,0,864);}
        printf("Bmask=%d nodes=%llu volume_cuts=%llu point_cuts=%llu empty_cuts=%llu relaxation_survivors=%llu\n",
            B,nodes,volcuts,pointcuts,emptycuts,alive);fflush(stdout);
    }
}
'''
seqs=prefixes(864,70)
data=[*H,*L,len(seqs)]
for s in seqs:data.extend([len(s),*s])
for B in Bs:
    stab=[g for g in aut if g[B]==B]
    data.extend([B,*(min(g[h] for g in stab) for h in H)])
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=240,check=True)

# Exact grouping by *unordered pencil profiles* for a second nonbinary line.
# No arrangement discarded here can survive even with arbitrary binary lines.
# Two skew pencils share no planes. Every other line is in at most one plane
# of each pencil, so its initial cube bonus (r_l-1)_+ is at most 1.
# At most C(kB,1)*C(kA,1) such bonuses, and a line in a B-plane of height u
# has cap zero. Count these potential bonuses by actual pencil intersections.
from functools import lru_cache
@lru_cache(None)
def possible(V,P):
    return bool(prefixes(V,P))
for u in (5,6):
    for v in (2,3):
        nj=alive=0; hist=Counter()
        for B in Bs:
            stab=[g for g in aut if g[B]==B]
            skew=[a for a in L if not any(sub(B|a,h) for h in H)]
            for A in sorted({min(g[l] for g in stab) for l in skew}):
                pb=[h for h in H if sub(B,h)]
                pa=[h for h in H if sub(A,h)]
                for bpat in combinations(range(len(pb)),0) if u==6 else (
                    bs for n in range(len(pb)+1) for bs in combinations(range(len(pb)),n)):
                    fb=[u+(j in bpat) for j in range(len(pb))]
                    if tuple(sorted(pb[j] for j in bpat))!=min(tuple(sorted(g[pb[j]] for j in bpat)) for g in stab if g[A]==A):continue
                    gain=sum((f&h).bit_count()>=2 for f,t in zip(pb,fb) if t>u for h in pa)
                    for fa in __import__('itertools').combinations_with_replacement(range(v,7),len(pa)):
                        ds=[12+(len(p)-1)*w-sum(cs) for p,w,cs in ((pb,u,fb),(pa,v,fa))]
                        if min(ds)<0:continue
                        V=1728-sum(t**3 for t in (*fb,*fa))
                        P=165-sum(comb(t,3) for t in (*fb,*fa))
                        for pp,w,dd in zip((pb,pa),(u,v),ds):
                            V+=(len(pp)-1)*w**3-3*dd*w*w
                            P+=(1-dd)*comb(w,2)+(len(pp)-1)*comb(w,3)
                        nj+=1
                        if possible(V+gain,P):
                            alive+=1;hist[(name(B),name(A))]+=1
        print("two marked lines",u,v,"unordered-profile jobs",nj,"survive price",alive,
              "ordered skew-pair orbits with survivors",len(hist),flush=True)
```

```python
# Height six, b_B=6, with arbitrary binary heights on EVERY other line.
# Apply the interval cuts during branching, then propagate mandatory binary
# lines at the surviving prefixes. All pruning comparisons are integral.
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import tempfile, subprocess

pts=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(pts,2)]
pairs=[pts[i]|pts[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=pairs[0]|pairs[2]
Q=[s|t for s,t in combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in combinations(pts,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Bs=sorted({min(g[l] for g in aut) for l in L})
def prefixes(t,v,p,ss=()):
    if p<=0:
        yield ss
    elif t>=3 and (t**3-6)*p<=v*comb(t,3):
        if v>=t**3-6:
            yield from prefixes(t,v-t**3+6,p-comb(t,3),ss+(t,))
        yield from prefixes(t-1,v,p,ss)
seqs=list(prefixes(6,863,71))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
struct Edge{int s,t;};
int H[41],L[28],B,ib,orb[41],ht[41],elig[28],A[28],N[28],idx[8][41];
unsigned long long keyp[8],nodes,leaves,forced,pcuts,ecuts,vcuts,flpcuts,alive;
vector<int> ins[41],pen[28],off,seq;
vector<vector<int>> packs[41];
unordered_map<unsigned long long,bool> memo[8];
auto deadline_=chrono::steady_clock::now(),global_=deadline_;
bool expired;
int cube(int j){return j*j*j;}
int C2(int j){return j*(j-1)/2;}
int C3(int j){return j*(j-1)*(j-2)/6;}
// Only verifies obstructions; no failure to find a packing is used to prune.
bool reject(const vector<Edge>& v,int cash){
    if(cash<0)return true;
    int m=v.size(),n=m+8,bas[8];
    if(!m)return false;
    for(int i=0;i<m;++i){
        if(v[i].t>cash)return true;
        for(int j=0;j<i;++j)if(!(v[i].s&v[j].s)&&v[i].t+v[j].t>cash)return true;
    }
    if(n>=84)return false;
    double a[9][84]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(v[i].s>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].t;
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
        if(!(fabs(a[e][n])<2))return false;
        auto edge=v[bas[e]];
        long long z=max(0LL,llround(100000*a[e][n]));
        val+=z*edge.t;
        for(int k=0;k<8;++k)if(edge.s>>k&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool interval(int e,const int *b,const int *h){
    int p=e==8?0:1<<e,w[8]={},cash=12;vector<Edge> v;
    for(int l=0;l<28;++l)if(b[l]){
        if(!p)v.push_back({L[l],b[l]});
        else if(p&L[l]){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
    }
    for(int j=0;j<41;++j)if(h[j]&&(!p||(H[j]&p))){
        if(!p&&(H[j]&B)==B&&h[j]==6)continue;
        int t=h[j];for(int k=0;k<8;++k)if(H[j]>>k&1)t-=w[k];
        if(t>0)v.push_back({H[j]&~p,t});
    }
    return reject(v,cash);
}
int baseb[28];
bool cached(int e){
    auto &m=memo[e];auto it=m.find(keyp[e]);if(it!=m.end())return it->second;
    bool s=interval(e,baseb,ht);m.emplace(keyp[e],s);return s;
}
void leaf(int Vbase){
    ++leaves;int b[28],h[41];copy(baseb,baseb+28,b);copy(ht,ht+41,h);
    bool ch=true;
    while(ch){
        ch=false;
        for(int l=0;l<28;++l)if(l!=ib){
            int sum=0,cost=0;for(int j:pen[l]){sum+=h[j];cost+=max(0,h[j]-1);}
            if(sum>12){
                if(!elig[l]||cost>11){++forced;return;}
                if(!b[l]){b[l]=1;ch=true;}
            }
        }
        for(int j=0;j<41;++j){
            int t=h[j];
            for(auto &s:packs[j]){int z=0;for(int l:s)z+=b[l];t=max(t,z);}
            if(t>6||(ht[j]&&t>ht[j])){++forced;return;}
            if(t>h[j]){h[j]=t;ch=true;}
        }
    }
    int upper=Vbase;
    for(int l=0;l<28;++l)if(elig[l])
        upper+=b[l]?A[l]-12:max(0,A[l]-12);
    for(int j:off)if(!ht[j]&&h[j]){
        int cap=0;for(int l:ins[j])cap+=elig[l];
        int loss=10000;
        for(int t=h[j];t<=6;++t){
            int n=(t==1)?1:(__builtin_popcount((unsigned)H[j])*t/2);
            loss=min(loss,cube(t)-t*min(n,cap));
        }
        upper-=loss;
    }
    if(upper<=0){++vcuts;return;}
    for(int e=0;e<=8;++e)if(interval(e,b,h)){++flpcuts;return;}
    ++alive;
    if(alive<=2){
        int V=1728,P=165;
        for(int j=0;j<41;++j){V-=cube(h[j]);P-=C3(h[j]);}
        for(int l=0;l<28;++l){
            int k=pen[l].size(),d=12+(k-1)*b[l];
            for(int j:pen[l])d-=h[j];
            V+=(k-1)*cube(b[l])-3*d*b[l]*b[l];
            P+=(1-d)*C2(b[l])+(k-1)*C3(b[l]);
        }
        printf("OPEN Bmask=%d U=%d minimal(V,P)=(%d,%d) lines",B,upper,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);
    }
}
void dfs(int dep,int from,int V){
    ++nodes;if((nodes&2047)==0&&chrono::steady_clock::now()>deadline_){expired=true;return;}
    // Two independent upper bounds: cost one per low incidence, or c_H per
    // low incidence. Future high planes improve the respective bonuses by
    // at most six and 6*t. Counts include only retained high incidences.
    int u1=V,u2=V;
    for(int l=0;l<28;++l)if(elig[l]){
        u1+=max(0,N[l]-1);u2+=max(0,A[l]-12);
    }
    for(int k=dep;k<(int)seq.size();++k){int t=seq[k];u1-=cube(t)-6;u2-=cube(t)-6*t;}
    if(min(u1,u2)<=0){++vcuts;return;}
    if(dep==(int)seq.size()){leaf(V);return;}
    int t=seq[dep];
    for(int ix=from;ix<(int)off.size();++ix){
        if(expired)return;
        int j=off[ix];if(ht[j]||(!dep&&orb[j]!=H[j]))continue;
        bool bad=false;
        for(int l:ins[j])if(A[l]+t-(N[l]+1)*elig[l]>12-elig[l]){bad=true;break;}
        if(bad)continue;
        ht[j]=t;for(int l:ins[j]){A[l]+=t;++N[l];}
        for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]|=(unsigned long long)t<<(3*idx[e][j]);
        for(int e=0;e<8;++e)if((H[j]>>e&1)&&cached(e)){bad=true;++pcuts;break;}
        if(!bad&&dep>=2&&interval(8,baseb,ht)){bad=true;++ecuts;}
        if(!bad)dfs(dep+1,dep+1<(int)seq.size()&&seq[dep+1]==t?ix+1:0,V-cube(t));
        for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]^=(unsigned long long)t<<(3*idx[e][j]);
        for(int l:ins[j]){A[l]-=t;--N[l];}ht[j]=0;
    }
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((L[l]&H[j])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(p&H[j]){
            vector<int> s;for(int l:ins[j])if(p&L[l])s.push_back(l);packs[j].push_back(s);
        }
        for(int l:ins[j])for(int f:ins[j])if(l<f&&!(L[l]&L[f]))packs[j].push_back({l,f});
    }
    int n;if(scanf("%d",&n)!=1)return 2;vector<vector<int>> all(n);
    for(auto &s:all){int k;if(scanf("%d",&k)!=1)return 2;s.resize(k);
        for(int &v:s)if(scanf("%d",&v)!=1)return 2;}
    global_=chrono::steady_clock::now()+chrono::seconds(252);
    while(scanf("%d",&B)==1){
        for(int &o:orb)if(scanf("%d",&o)!=1)return 2;
        ib=find(L,L+28,B)-L;fill(baseb,baseb+28,0);baseb[ib]=6;off.clear();
        fill(A,A+28,0);fill(N,N+28,0);fill(elig,elig+28,1);
        for(int j=0;j<41;++j){
            ht[j]=((H[j]&B)==B)?6:0;
            if(!ht[j])off.push_back(j);else for(int l:ins[j]){A[l]+=6;++N[l];elig[l]=0;}
        }
        for(int e=0;e<8;++e){int k=0;keyp[e]=0;memo[e].clear();
            for(int j:off)if(H[j]>>e&1)idx[e][j]=k++;
            if(k>21)return 2;
        }
        nodes=leaves=forced=pcuts=ecuts=vcuts=flpcuts=alive=0;expired=false;
        deadline_=min(global_,chrono::steady_clock::now()+chrono::seconds(54));
        int done=0;for(auto &s:all){seq=s;dfs(0,0,864);if(expired)break;++done;}
        printf("Bmask=%d prefixes_done=%d/%d nodes=%llu early_point=%llu early_empty=%llu closure_inputs=%llu forced_conflicts=%llu strengthened_interval_cuts=%llu all_volume_cuts=%llu surviving_prefixes=%llu %s\n",
                B,done,n,nodes,pcuts,ecuts,leaves,forced,flpcuts,vcuts,alive,
                expired?"TIMEOUT":alive?"OPEN":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
data=[*H,*L,len(seqs)]
for s in seqs:data.extend([len(s),*s])
for B in sorted(Bs,key=lambda b:-len([h for h in H if sub(b,h)])):
    stab=[g for g in aut if g[B]==B]
    data.extend([B,*(min(g[h] for g in stab) for h in H)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

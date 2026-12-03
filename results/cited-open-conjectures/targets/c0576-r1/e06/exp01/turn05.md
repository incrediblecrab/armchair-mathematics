```python
# Exact integral subsearch of the unrestricted height-6 model: b_B=6,
# all other b=0. Test the simultaneous point and empty-interval allocations,
# not just disjoint subfamilies. Standalone; no files from earlier runs.
import itertools, math, tempfile, subprocess, pathlib
pt=[1<<i for i in range(8)]
L=[sum(z) for z in itertools.combinations(pt,2)]
pairs=[pt[i]|pt[i+4] for i in range(4)]
X=pairs[0]|pairs[2]
Q=[s|t for s,t in itertools.combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in itertools.combinations(pt,3) if not any(sum(z)&q==sum(z) for q in Q)])
prof=[]
for ct in itertools.product(range(4+1),range(7+1),range(14+1),range(32+1)):
    V=864-sum(n*t**3 for t,n in zip((6,5,4,3),ct))
    P=70-sum(n*math.comb(t,3) for t,n in zip((6,5,4,3),ct))
    if V>=1 and P<=-1:prof.append(ct)
print("complete candidate (n6,n5,n4,n3) list:",prof,flush=True)
# Dropping off-pencil heights 1,2 leaves P unchanged and can only increase V.
# It preserves nefness on this face since the lowered planes contain no
# positive line. The five pencil baselines all simplify to V=864,P=70.
aut=[]
for pi in itertools.permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in itertools.product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Bs=sorted({min(g[l] for g in aut) for l in L})
src=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
int H[41],L[28],B,ht[41],orb[41],load_[28],special[8];
int localidx[8][41];
unsigned long long key_[8];
vector<int> inside[41],off,types;
int goal,found;
long long nodes,lcuts,pcuts,ecuts,unknowns;
unordered_map<unsigned long long,char> cache_[8];
struct Edge {int mask,h;};
// 1 = explicit integer-scaled fractional packing refutes feasibility;
// 0 = explicit rational cover meets budget; 2 = numerical suggestion only.
int lp(const vector<Edge>& v,int budget) {
    if(v.empty())return 0;
    int m=v.size(),n=m+8,bas[8];
    double a[9][60]={};
    for(int e=0;e<8;++e) {
        for(int i=0;i<m;++i)a[e][i]=(v[i].mask>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].h;
    for(int step=0;step<150;++step) {
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8) {
            double q=a[e][n]/a[e][j];
            if(r<0||q<a[r][n]/a[r][j]-1e-8||
               (fabs(q-a[r][n]/a[r][j])<1e-8 && bas[e]<bas[r]))r=e;
        }
        if(r<0)return 2;
        double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
        for(int e=0;e<=8;++e)if(e!=r) {
            double f=a[e][j];if(fabs(f)<1e-13)continue;
            for(int t=0;t<=n;++t)a[e][t]-=f*a[r][t];
        }
        bas[r]=j;
    }
    if(a[8][n]>budget+1e-8) {
        long long val=0,charge[8]={};
        for(int e=0;e<8;++e)if(bas[e]<m) {
            auto edge=v[bas[e]];
            long long z=max(0LL,llround(100000*a[e][n]));
            val+=z*edge.h;
            for(int k=0;k<8;++k)if(edge.mask>>k&1)charge[k]+=z;
        }
        if(val>budget*(*max_element(charge,charge+8)))return 1;
    }
    for(int den: {1,2,3,4,5,6,7,8,9,10,12,24,60,420,2520}) {
        int w[8]={},sum=0;bool ok=true;
        for(int e=0;e<8;++e)sum+=(w[e]=max(0,(int)llround(den*a[8][m+e])));
        if(sum>budget*den)continue;
        for(auto edge:v){
            int s=0;for(int e=0;e<8;++e)if(edge.mask>>e&1)s+=w[e];
            if(s<edge.h*den){ok=false;break;}
        }
        if(ok)return 0;
    }
    return 2;
}
int point(int e){
    auto &c=cache_[e];auto it=c.find(key_[e]);if(it!=c.end())return it->second;
    vector<Edge> v;
    int p=1<<e;
    if(!(B&p))v.push_back({special[e]&~p,6});
    for(int j:off)if(ht[j]&&(H[j]&p))v.push_back({H[j]&~p,ht[j]});
    int result=lp(v,(B&p)?6:12);
    c[key_[e]]=result;return result;
}
int emptyface(){
    vector<Edge> v={{B,6}};
    for(int j:off)if(ht[j])v.push_back({H[j],ht[j]});
    return lp(v,12);
}
void search(int depth,int from){
    ++nodes;
    if(depth==goal) {
        int s=emptyface();
        if(s==1){++ecuts;return;}
        for(int e=0;e<8;++e){
            int t=point(e);if(t==1){++pcuts;return;}s=max(s,t);
        }
        if(s==2)++unknowns;
        ++found;
        if(found<=2){
            printf("survivor Bmask=%d cover_status=%d offplane mask:height",B,s);
            for(int j:off)if(ht[j])printf(" %d:%d",H[j],ht[j]);
            puts("");fflush(stdout);
        }
        return;
    }
    int t=types[depth];
    for(int ix=from;ix<(int)off.size();++ix){
        int j=off[ix];if(ht[j]||(!depth&&orb[j]!=H[j]))continue;
        bool ok=true;
        for(int l:inside[j])if(load_[l]+t>12){ok=false;break;}
        if(!ok){++lcuts;continue;}
        ht[j]=t;
        for(int l:inside[j])load_[l]+=t;
        for(int e=0;e<8;++e)if(H[j]>>e&1)
            key_[e]|=((unsigned long long)t)<<(3*localidx[e][j]);
        for(int e=0;e<8;++e)if((H[j]>>e&1)&&point(e)==1){ok=false;++pcuts;break;}
        if(ok && depth>=2 && emptyface()==1){++ecuts;ok=false;}
        if(ok)search(depth+1,depth+1<goal&&types[depth+1]==t?ix+1:0);
        for(int e=0;e<8;++e)if(H[j]>>e&1)
            key_[e]^=((unsigned long long)t)<<(3*localidx[e][j]);
        for(int l:inside[j])load_[l]-=t;
        ht[j]=0;
    }
}
int main(){
    for(int &h:H)scanf("%d",&h);for(int &l:L)scanf("%d",&l);
    int np;scanf("%d",&np);vector<array<int,4>> prof(np);
    for(auto &ct:prof)for(int &i:ct)scanf("%d",&i);
    for(int j=0;j<41;++j)for(int l=0;l<28;++l)
        if((H[j]&L[l])==L[l])inside[j].push_back(l);
    while(scanf("%d",&B)==1){
        for(int &o:orb)scanf("%d",&o);
        off.clear();fill(load_,load_+28,0);
        for(int j=0;j<41;++j)if((H[j]&B)==B){
            for(int l:inside[j])load_[l]+=6;
            for(int e=0;e<8;++e)if((H[j]>>e&1)&&!(B>>e&1))special[e]=H[j];
        }else off.push_back(j);
        for(int e=0;e<8;++e){int n=0;cache_[e].clear();
            for(int j:off)if(H[j]>>e&1)localidx[e][j]=n++;
            if(n>21)return 2;
        }
        nodes=lcuts=pcuts=ecuts=unknowns=found=0;
        for(auto ct:prof){
            types.clear();for(int k=0;k<4;++k)for(int i=0;i<ct[k];++i)types.push_back(6-k);
            goal=types.size();search(0,0);
        }
        printf("Bmask=%d visited=%lld linecuts=%lld pointcuts=%lld emptycuts=%lld leaves=%d uncertified_feasible=%lld\n",
            B,nodes,lcuts,pcuts,ecuts,found,unknowns);fflush(stdout);
    }
}
'''
data=[*H,*L,len(prof),*(v for t in prof for v in t)]
for B in Bs:
    gr=[g for g in aut if g[B]==B]
    data.extend([B,*(min(g[h] for g in gr) for h in H)])
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-o",str(p/"s"),str(p/"s.cpp")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=274,check=True)
```

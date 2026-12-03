```python
# Close the remaining C=7, b_B=7 case. All B-pencil planes are fixed at 7.
# A coplanar second line must be zero; a skew nonbinary line is excluded
# by the established (7,2) and larger-sum results. No other support filter.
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
V0=12**3-7**3-3*5*7**2
P0=comb(11,3)-comb(7,3)+(1-5)*comb(7,2)
def pref(t,v,p,T=()):
    if p<=0:
        yield T
    elif t>=3 and (t**3-6)*p<=v*comb(t,3):
        if v>=t**3-6:yield from pref(t,v-t**3+6,p-comb(t,3),T+(t,))
        yield from pref(t-1,v,p,T)
seqs=list(pref(5,V0-1,P0+1))
print("pencil baseline (V,P)",(V0,P0),"descending negative-Euler prefixes",len(seqs),
      "length range",(min(map(len,seqs)),max(map(len,seqs))),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using Line=array<int,28>; using Plane=array<int,41>;
int H[41],L[28],B,ib,idx[8][41],orb[41],elig[28],N[28],A[28],V0,P0;
Line only{};Plane ht{};
vector<int> off,pen[28],ins[41];vector<vector<int>> pk[41];
unsigned long long keyp[8],nodes,leaf,earlyp,earlye,vol,forced,late,alive;
unordered_map<unsigned long long,bool> memo[8];
auto deadline_=chrono::steady_clock::now(),global_=deadline_;
bool timed;
int cube(int t){return t*t*t;}
struct Node{int child[6]={},d1=1000000,d2=1000000;bool end=false;};
vector<Node> trie(1);
void price(int k){
    if(trie[k].end){trie[k].d1=trie[k].d2=0;return;}
    for(int t=3;t<=5;++t)if(int n=trie[k].child[t]){
        price(n);trie[k].d1=min(trie[k].d1,cube(t)-6+trie[n].d1);
        trie[k].d2=min(trie[k].d2,cube(t)-6*t+trie[n].d2);
    }
}
// The only LP-based rejection is a strictly violated integer packing.
// A failed or inconclusive simplex attempt never prunes a branch.
struct Edge{int s,h;};
bool reject(const vector<Edge>& v,int cash){
    if(cash<0)return true;
    int m=v.size(),n=m+8,bas[8];if(!m||n>=80)return false;
    for(int i=0;i<m;++i){
        if(v[i].h>cash)return true;
        for(int j=0;j<i;++j)if(!(v[i].s&v[j].s)&&v[i].h+v[j].h>cash)return true;
    }
    double a[9][80]={};
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(v[i].s>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].h;
    for(int st=0;st<100;++st){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j<0)break;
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
        long long z=max(0LL,llround(100000*a[e][n]));auto [s,h]=v[bas[e]];
        val+=z*h;for(int k=0;k<8;++k)if(s>>k&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool interval(int e,const Line& b,const Plane& h){
    int p=e==8?0:1<<e,w[8]={},cash=12;vector<Edge> v;
    for(int l=0;l<28;++l)if(b[l]){
        if(!p)v.push_back({L[l],b[l]});
        else if(p&L[l]){w[__builtin_ctz((unsigned)(L[l]^p))]=b[l];cash-=b[l];}
    }
    for(int j=0;j<41;++j)if(h[j]&&(!p||(H[j]&p))){
        if(!p&&(H[j]&B)==B)continue; // line B already pays this entire demand
        int t=h[j];for(int k=0;k<8;++k)if(H[j]>>k&1)t-=w[k];
        if(t>0)v.push_back({H[j]&~p,t});
    }
    return reject(v,cash);
}
bool point(int e){
    auto &m=memo[e];auto it=m.find(keyp[e]);if(it!=m.end())return it->second;
    bool s=interval(e,only,ht);m.emplace(keyp[e],s);return s;
}
void finish(){
    ++leaf;Line b=only;Plane h=ht;
    for(;;){
        bool ch=false;
        for(int l=0;l<28;++l){
            int d=12+((int)pen[l].size()-1)*b[l];for(int j:pen[l])d-=h[j];
            if(d<0){
                if(b[l]||!elig[l]){++forced;return;}
                b[l]=1;ch=true;
            }
        }
        for(int j:off){
            int u=h[j];for(auto &z:pk[j]){int s=0;for(int l:z)s+=b[l];u=max(u,s);}
            if(u>5||(ht[j]&&u>ht[j])){++forced;return;}
            if(u>h[j]){h[j]=u;ch=true;}
        }
        if(!ch)break;
    }
    int V=1728,P=165;
    for(int t:h){V-=cube(t);P-=t*(t-1)*(t-2)/6;}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),t=b[l],d=12+(k-1)*t;
        for(int j:pen[l])d-=h[j];
        V+=(k-1)*cube(t)-3*d*t*t;
        P+=(1-d)*t*(t-1)/2+(k-1)*t*(t-1)*(t-2)/6;
    }
    // If a nef lift exists, its unshifted top/point allocations work at
    // this closure. Local star/matching bounds and pencil bounds ensure
    // the other intervals. The closure is therefore conditionally nef;
    // its effective difference from the lift gives V_closure >= V_lift.
    if(V<=0){++vol;return;}
    for(int e=0;e<=8;++e)if(interval(e,b,h)){++late;return;}
    ++alive;printf("OPEN Bmask=%d V=%d P=%d lines",B,V,P);
    for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
    printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
    puts("");fflush(stdout);
}
void dfs(int k,int prev,int from,int V){
    ++nodes;if((nodes&1023)==0&&chrono::steady_clock::now()>deadline_){timed=true;return;}
    // For omitted planes, charge respectively 1 or c_H per incident
    // positive binary line. Both are paid by c_H^3: at c=1 only one
    // line is possible, at c=2 at most four, and otherwise at most six.
    int b1=V-trie[k].d1,b2=V-trie[k].d2;
    for(int l=0;l<28;++l)if(elig[l]){
        b1+=max(0,N[l]-1);b2+=max(0,A[l]-12);
    }
    if(min(b1,b2)<1){++vol;return;}
    if(trie[k].end){finish();return;}
    for(int t=5;t>=3;--t)if(int n=trie[k].child[t]){
        for(int x=(t==prev?from:0);x<(int)off.size();++x){
            if(timed||alive)return;
            int j=off[x];if(ht[j]||(!k&&orb[j]!=H[j]))continue;
            bool bad=false;
            for(int l:ins[j])if(A[l]+t-(N[l]+1)*elig[l]>12-elig[l]){bad=true;break;}
            if(bad)continue;
            ht[j]=t;for(int l:ins[j]){A[l]+=t;++N[l];}
            for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]|=(unsigned long long)t<<(3*idx[e][j]);
            for(int e=0;e<8;++e)if((H[j]>>e&1)&&point(e)){bad=true;++earlyp;break;}
            if(!bad&&k&&interval(8,only,ht)){bad=true;++earlye;}
            if(!bad)dfs(n,t,x+1,V-cube(t));
            for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]^=(unsigned long long)t<<(3*idx[e][j]);
            for(int l:ins[j]){A[l]-=t;--N[l];}ht[j]=0;
        }
    }
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((L[l]&H[j])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(p&H[j]){
            vector<int>s;for(int l:ins[j])if(p&L[l])s.push_back(l);pk[j].push_back(s);}
        for(int l:ins[j])for(int m:ins[j])if(l<m&&!(L[m]&L[l]))pk[j].push_back({l,m});
    }
    int ns;if(scanf("%d%d%d",&V0,&P0,&ns)!=3)return 2;
    while(ns--){
        int len,k=0;if(scanf("%d",&len)!=1)return 2;
        while(len--){int t;if(scanf("%d",&t)!=1)return 2;
            if(!trie[k].child[t]){trie[k].child[t]=trie.size();trie.emplace_back();}
            k=trie[k].child[t];
        }trie[k].end=true;
    }
    price(0);global_=chrono::steady_clock::now()+chrono::seconds(255);
    while(scanf("%d",&B)==1){
        for(int &s:orb)if(scanf("%d",&s)!=1)return 2;
        ib=find(L,L+28,B)-L;only.fill(0);only[ib]=7;ht.fill(0);off.clear();
        fill(A,A+28,0);fill(N,N+28,0);fill(elig,elig+28,1);
        for(int j=0;j<41;++j)if((H[j]&B)==B){
            ht[j]=7;for(int l:ins[j]){A[l]+=7;++N[l];elig[l]=0;}
        }else off.push_back(j);
        for(int e=0;e<8;++e){int n=0;keyp[e]=0;memo[e].clear();
            for(int j:off)if(H[j]>>e&1)idx[e][j]=n++;if(n>21)return 2;}
        nodes=leaf=earlyp=earlye=vol=forced=late=alive=0;timed=false;
        deadline_=min(global_,chrono::steady_clock::now()+chrono::seconds(50));
        dfs(0,0,0,V0);
        printf("Bmask=%d nodes=%llu early_point=%llu early_empty=%llu volume=%llu closure_inputs=%llu closure_conflicts=%llu strengthened_cuts=%llu %s\n",
            B,nodes,earlyp,earlye,vol,leaf,forced,late,alive?"OPEN VECTOR":timed?"NOT EXHAUSTED":"EXACT EXCLUSION");fflush(stdout);
    }
}
'''
data=[*H,*L,V0,P0,len(seqs)]
for s in seqs:data.extend((len(s),*s))
for B in sorted(Bs,key=lambda b:-sum(sub(b,h) for h in H)):
    gr=[g for g in aut if g[B]==B]
    data.extend((B,*(min(g[h] for g in gr) for h in H)))
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=269,check=True)
```

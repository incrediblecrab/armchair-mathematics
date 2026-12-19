```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
F = [f for f in it.combinations(range(12), 3) if all(e in E for e in it.combinations(f, 2))]
FE = [[E.index(e) for e in it.combinations(f, 2)] for f in F]
autos = list(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
def action(items, g):
    return [items.index(tuple(sorted(g[v] for v in x))) for x in items]
EP = [action(E, g) for g in autos]
FP = [action(F, g) for g in autos]
def reps(k):
    todo = set(it.combinations(range(20), k))
    if k == 2:
        todo = {s for s in todo if len(set(F[s[0]]) & set(F[s[1]])) == 2}
    while todo:
        s = min(todo)
        imgs = [tuple(sorted(p[i] for i in s)) for p in FP]
        orb = set(imgs)
        todo -= orb
        stab = [p for p, q in enumerate(imgs) if q == s]
        seen = set()
        left = set(range(20))
        steps = []
        while left:
            def key(i):
                old = len(seen.intersection(FE[i]))
                n = 4 if i in s else 9
                return (0 if old == 3 else math.comb(n-old-1, 2-old), -old, n, i)
            i = min(left, key=key)
            left.remove(i)
            old = [e for e in FE[i] if e in seen]
            new = [e for e in FE[i] if e not in seen]
            seen.update(new)
            steps.append([4 if i in s else 9, len(old), *old, *new])
        yield [k, *s, len(orb), len(stab), *stab, *(x for row in steps for x in row)]
def initializer(x):
    if isinstance(x, (tuple, list)):
        return "{" + ",".join(map(initializer, x)) + "}"
    return str(x)
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using I=long long;
const int E[30][2]=@E@, FE[20][3]=@FE@, P[120][30]=@EP@;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
const U ALL=(1ULL<<35)-1;
int col[35], ov[35][35], sz[4][4];
U allow_[4][4][35];
void init(){
    int n=0;
    for(int a=0;a<128;a++)if(pc(a)==3)col[n++]=a;
    assert(n==35);
    for(int a=0;a<35;a++)for(int b=0;b<35;b++){
        int t=ov[a][b]=pc(col[a]&col[b]);
        for(int l=0;l<=t;l++)for(int h=t;h<=3;h++)allow_[l][h][a]|=1ULL<<b;
    }
    for(int l=0;l<4;l++)for(int h=l;h<4;h++)sz[l][h]=pc(allow_[l][h][0]);
    // Independent check of every endpoint extension rule against literal walks.
    for(int a=0;a<35;a++){
        U reach=1ULL<<a;
        for(int len=1;len<=9;len++){
            U next=0;
            for(U q=reach;q;q&=q-1)next|=allow_[0][0][idx(q)];
            reach=next;
            for(int b=0;b<35;b++)
                assert(bool(reach>>b&1)==(len%2 ? 1+2*ov[a][b]<=len : 2*(3-ov[a][b])<=len));
        }
    }
}
int low(int L){return L%2 ? 0 : max(0,3-L/2);}
int high(int L){return L%2 ? min(3,L/2) : 3;}
struct CSP{
    int n,m; const int (*ed)[2]; int lo[30],hi[30],out[12];
    int nb[12][12],ei[12][12],deg[12],score[12],fuel;
    bool put(U*d,int v,int c){
        if(!(d[v]>>c&1))return false;
        d[v]=1ULL<<c;
        for(int j=0;j<deg[v];j++){
            int w=nb[v][j],i=ei[v][j];d[w]&=allow_[lo[i]][hi[i]][c];
            if(!d[w])return false;
        }
        return true;
    }
    int dfs(U*d,unsigned left){
        if(!left){
            for(int i=0;i<n;i++)out[i]=col[idx(d[i])];
            for(int i=0;i<m;i++){
                int t=pc(out[ed[i][0]]&out[ed[i][1]]);
                assert(lo[i]<=t && t<=hi[i]);
            }
            return 1;
        }
        if(--fuel<0)return -1;
        int v=-1,z=99;
        for(unsigned s=left;s;s&=s-1){
            int w=idx(s),a=pc(d[w]);
            if(a<z || (a==z && score[w]>score[v])){z=a;v=w;}
        }
        for(U opts=d[v];opts;opts&=opts-1){
            U e[12];copy(d,d+n,e);
            if(put(e,v,idx(opts))){
                int ans=dfs(e,left^(1u<<v));if(ans)return ans;
            }
        }
        return 0;
    }
    int solve(int limit){
        fuel=limit;fill(deg,deg+n,0);fill(score,score+n,0);
        int anchor=-1,best=36;
        for(int i=0;i<m;i++){
            int v=ed[i][0],w=ed[i][1];
            if(lo[i]>hi[i])return 0;
            int k=sz[lo[i]][hi[i]];
            if(k<35){
                nb[v][deg[v]]=w;ei[v][deg[v]++]=i;
                nb[w][deg[w]]=v;ei[w][deg[w]++]=i;
                score[v]+=35-k;score[w]+=35-k;
            }
            if(k<best){best=k;anchor=i;}
        }
        int a=ed[anchor][0],b=ed[anchor][1];
        for(int t=lo[anchor];t<=hi[anchor];t++){
            int c=0;while(ov[0][c]!=t)c++;
            U d[12];fill(d,d+n,ALL);
            if(put(d,a,0)&&put(d,b,c)){
                int ans=dfs(d,((1u<<n)-1)^(1u<<a)^(1u<<b));if(ans)return ans;
            }
        }
        return 0;
    }
};
// Eliminate vertices on both sheets, detecting opposite-parity parallel routes.
// Distances >=9 are irrelevant. Every newly formed odd walk of length <=7
// is a rejection; conversely a shortest odd cycle compresses to such a pair.
bool eligible(int n,int m,const int ed[][2],const int*L,const int*other=nullptr){
    int d[12][12][2];
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)d[i][j][0]=d[i][j][1]=9;
    for(int i=0;i<m;i++){
        int *a=d[ed[i][0]][ed[i][1]],x=L[i];a[x%2]=min(a[x%2],x);
        if(other && other[i]){x=other[i];a[x%2]=min(a[x%2],x);}
        if(a[0]+a[1]<9)return false;
    }
    for(int u=0;u<n;u++)for(int a=u+1;a<n;a++){
        auto x=d[u][a];if(min(x[0],x[1])>=8)continue;
        for(int b=a+1;b<n;b++){
            auto y=d[u][b],z=d[a][b];
            z[0]=min({z[0],x[0]+y[0],x[1]+y[1]});
            z[1]=min({z[1],x[0]+y[1],x[1]+y[0]});
            if(z[0]+z[1]<9)return false;
        }
    }
    return true;
}
I caps[4]={};vector<int> demands;
void capsearch(){
    int ed[12][2],L[12],other[12]={},m=0,diag=-1;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(j-i!=3){
        ed[m][0]=i;ed[m][1]=j;if(i==0 && j==2)diag=m;m++;
    }
    assert(m==12 && diag>=0);
    int example[4]={-1,-1,-1,-1};
    CSP q{};q.n=6;q.m=12;q.ed=ed;
    for(int code=0;code<(1<<18);code++){
        int s=code;
        for(int i=0;i<12;i++){
            if(ed[i][1]<3){
                L[i]=i==diag?2:1;q.lo[i]=low(L[i]);q.hi[i]=high(L[i]);
            }else{
                L[i]=2+2*(s&3);s>>=2;other[i]=9-L[i];
                q.lo[i]=low(L[i]);q.hi[i]=high(other[i]);
            }
        }
        if(!eligible(6,12,ed,L,other))continue;
        int mask=0;
        for(int t=2;t<=3;t++){
            q.lo[diag]=q.hi[diag]=t;int r=q.solve(10000000);assert(r>=0);
            if(r)mask|=1<<(t-2);
        }
        caps[mask]++;if(example[mask]<0)example[mask]=code;
    }
    cout<<"CAP (mask bit 0=t2, bit 1=t3), counts and first base4 codes:";
    for(int i=0;i<4;i++)cout<<" "<<i<<":"<<caps[i]<<"@"<<example[i];
    cout<<endl;
    for(int i=1;i<=3;i++)if(caps[i]){
        bool minimal=true;
        for(int j=1;j<i;j++)if(caps[j] && (j&i)==j)minimal=false;
        if(minimal)demands.push_back(i);
    }
}
I totals[5][7]={},case_stats[4][4][3]={};
int example_count[5]={},sqr[4],k,orb,ns,stab[120],step_[20][5],L[30];
I raw,cl,good,glab;
void sample(const char* type,int a,int b,int r){
    if(example_count[k]++>=12)return;
    cout<<type<<" squares";
    for(int i=0;i<k;i++)cout<<" "<<sqr[i];
    cout<<" requirements "<<a<<" "<<b<<" status "<<r<<" lengths ";
    for(int v:L)cout<<v;
    cout<<endl;
}
void visit(){
    raw++;
    int equal=0;
    for(int j=0;j<ns;j++){
        auto p=P[stab[j]];
        int e=0;while(e<30 && L[e]==L[p[e]])e++;
        if(e==30)equal++;
        else if(L[e]>L[p[e]])return;
    }
    cl++;
    if(!eligible(12,30,E,L))return;
    assert(equal && 120%equal==0);good++;glab+=120/equal;
    CSP q{};q.n=12;q.m=30;q.ed=E;
    for(int i=0;i<30;i++){q.lo[i]=low(L[i]);q.hi[i]=high(L[i]);}
    if(k==4){
        int r=q.solve(3500);
        if(r<0)r=q.solve(50000);
        totals[k][4+(r==1?0:r==0?1:2)]++;
        if(r!=1)sample("FOUR RESIDUAL",0,0,r);
        return;
    }
    int diag[2]={-1,-1};
    for(int j=0;j<2;j++)for(int e:FE[sqr[j]])if(L[e]==2)diag[j]=e;
    assert(diag[0]>=0 && diag[1]>=0);
    bool all=true;
    for(int a:demands)for(int b:demands){
        for(int e:diag){q.lo[e]=2;q.hi[e]=3;}
        for(int j=0;j<2;j++){
            int d=j?b:a,e=diag[j];
            if(d==1)q.hi[e]=min(2,q.hi[e]);
            if(d==2)q.lo[e]=max(3,q.lo[e]);
        }
        int r=q.solve(3500);
        if(r<0)r=q.solve(50000);
        case_stats[a][b][r==1?0:r==0?1:2]++;
        if(r!=1){all=false;sample("TWO RESIDUAL",a,b,r);}
    }
    totals[k][all?4:5]++;
}
void rec(int depth){
    if(depth==20){visit();return;}
    auto q=step_[depth];int left=q[0],old=q[1];auto e=q+2;
    for(int j=0;j<old;j++)left-=L[e[j]];
    if(old==3){if(!left)rec(depth+1);return;}
    if(left<3-old)return;
    if(old==2){L[e[2]]=left;rec(depth+1);return;}
    for(int x=1;x<=left-(2-old);x++){
        L[e[old]]=x;
        if(old==1){L[e[2]]=left-x;rec(depth+1);}
        else for(int y=1;y<left-x;y++){L[e[1]]=y;L[e[2]]=left-x-y;rec(depth+1);}
    }
}
void summary(int t){
    cout<<"CENTERS kSquares="<<t<<" labeled/classes/eligible_labeled/eligible_classes/verified/residual0/residualBudget:";
    for(I x:totals[t])cout<<" "<<x;
    cout<<endl;
}
int main(){
    init();
    while(cin>>k){
        if(k==2){summary(4);capsearch();}
        for(int i=0;i<k;i++)cin>>sqr[i];
        cin>>orb>>ns;for(int i=0;i<ns;i++)cin>>stab[i];
        for(auto &row:step_)for(int &x:row)cin>>x;
        raw=cl=good=glab=0;rec(0);
        totals[k][0]+=raw*orb;totals[k][1]+=cl;
        totals[k][2]+=glab;totals[k][3]+=good;
    }
    summary(2);
    for(int a:demands)for(int b:demands){
        cout<<"CENTER JOINT DEMAND "<<a<<","<<b<<" verified/no/budget";
        for(auto x:case_stats[a][b])cout<<" "<<x;
        cout<<endl;
    }
}
'''
for key, data in [("E", E), ("FE", FE), ("EP", EP)]:
    source = source.replace("@"+key+"@", initializer(data))
spec = list(reps(4)) + list(reps(2))
print("face orbits", len(spec)-1, 1, "two corners", F[0], F[1], flush=True)
with tempfile.TemporaryDirectory(prefix="ico_joint_") as folder:
    tmp = Path(folder)
    (tmp/"run.cpp").write_text(source)
    compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    assert compiler, "no C++ compiler"
    subprocess.run([compiler, "-std=c++17", "-O3", str(tmp/"run.cpp"), "-o", str(tmp/"run")], check=True)
    subprocess.run([str(tmp/"run")], input="\n".join(" ".join(map(str, row)) for row in spec),
                   text=True, check=True)
```

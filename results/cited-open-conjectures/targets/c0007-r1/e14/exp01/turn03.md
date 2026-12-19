```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
from pysat.solvers import Solver

start = monotonic()
E = list(combinations(range(12), 2))
idx = {e:i+1 for i,e in enumerate(E)}
F = [[idx[a,b],idx[a,c],idx[b,c]] for a,b,c in combinations(range(12),3)]
F += [[-idx[a,f],-idx[b,f],-idx[b,e],-idx[c,e],-idx[c,d]]
      for a,b,c,d,e,f in combinations(range(12),6)]
cores = []
with Solver(name="g4", bootstrap_with=F) as solver:
    while solver.solve():
        m = solver.get_model()[:66]
        cores.append(sum(1<<j for j,v in enumerate(m) if v>0))
        solver.add_clause([-v for v in m])
assert Counter(x.bit_count() for x in cores) == {37:30,38:271}

# Work in the actual order of T, so two wing orders are compatible on T
# only when they use exactly the same core mask and marked positions.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using Row = array<int,25>;
int wt(int x){return __builtin_popcount((unsigned)x);}
int low(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(Row& b,int i,int j){b[i]|=1<<j;b[j]|=1<<i;}
bool clique(const Row& b,int s,int k){
    if(k==1)return s;
    while(wt(s)>=k){int v=low(s);s^=v;if(clique(b,s&b[ix(v)],k-1))return true;}
    return false;
}
struct St{int seen,right,four;};
bool append(const Row& b,const int *pre, St d,int v,St& out){
    int S=d.seen&b[v];
    for(int f=S&d.four;f;f-=low(f))
        if(pre[ix(f)]&S)return false;
    int a=d.four;
    for(int c=S&d.right;c;c-=low(c))a|=pre[ix(c)]&S;
    out={d.seen|(1<<v), d.right|S,a};
    return true;
}
struct W{
    int t,r,cost;
    array<int,4> h;
};
struct Search{
    Row T{},B{};
    int e, gap[4096]{}, cl[4096]{};
    bool bad[13][4096]{};
    int seq[18],pre1[25]{},pre2[25]{};
    vector<int> tw,special;
    vector<W> Wlist;
    vector<int> by[12][12];
    long long tried[2]{},accepted[2]{};
    long long oriented[2]{}, shared[2][2]{},pairings=0,coverpairs=0;
    long long assembled=0,dsurv=0,k5free=0,critical=0,smin=0;
    Row sample{}; int samplei=-1,samplej=-1;
    void init(){
        int sum=0;
        for(int i=0;i<12;i++)sum+=wt(T[i]);
        e=sum/2;cl[0]=1;
        for(int s=1;s<4096;s++){
            int b=low(s),h=s^b;
            cl[s]=cl[h]&&!(h&~T[ix(b)]);
        }
        // Every AP using one added vertex forbids one or two of its
        // T-neighbours in the specified insertion gap.
        int path[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int s=0;s<4096;s++)if(wt(s)==5){
            int v[5],n=0;
            for(int q=s;q;q-=low(q))v[n++]=ix(q);
            for(int j=0;j<=5;j++){
                int a[6],m=0; bool good=true;
                for(int l=0;l<6;l++)a[l]=l==j?-1:v[l-(l>j)];
                for(auto &ab:path){
                    int x=a[ab[0]],y=a[ab[1]];
                    if(min(x,y)<0)m|=1<<max(x,y);
                    else if(!(T[x]&(1<<y))){good=false;break;}
                }
                if(good)for(int g=j?v[j-1]+1:0;g<=(j==5?12:v[j]);g++)bad[g][m]=true;
            }
        }
        for(int g=0;g<=12;g++){
            for(int bit=1;bit<4096;bit*=2)
                for(int s=0;s<4096;s++)if(s&bit)bad[g][s]|=bad[g][s^bit];
            for(int s=0;s<4096;s++)if(!bad[g][s])gap[s]|=1<<g;
        }
    }
    void addwing(Row& b,const W& w,int off){
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)edge(b,off+i,off+j);
        edge(b,off,off+5);
        for(int j=0;j<4;j++){
            if(j>=w.r)edge(b,off+j+1,off+5);
            for(int q=w.h[j];q;q-=low(q))edge(b,off+j+1,ix(q));
        }
        for(int q=w.t;q;q-=low(q))edge(b,off+5,ix(q));
    }
    // Merge the already ordered non-twins with all remaining true twins.
    bool stage2(int x,int y,int n,St d){
        if(x==n && y==(int)tw.size())return true;
        St q;
        if(y<(int)tw.size()){
            int v=tw[y];pre2[v]=d.seen;
            if(append(B,pre2,d,v,q)&&stage2(x,y+1,n,q))return true;
        }
        if(x<n){
            int v=seq[x];pre2[v]=d.seen;
            if(append(B,pre2,d,v,q)&&stage2(x+1,y,n,q))return true;
        }
        return false;
    }
    // First merge only the non-twin wing vertices with the prescribed T.
    bool stage1(int t,int rem,int n,St d){
        if(t==12&&!rem)return stage2(0,0,n,{0,0,0});
        for(int h=rem;h;h-=low(h))
            if(!(gap[B[ix(h)]&4095]>>t))return false;
        St q;
        if(t<12){
            pre1[t]=d.seen;seq[n]=t;
            if(append(B,pre1,d,t,q)&&stage1(t+1,rem,n+1,q))return true;
        }
        for(int h=rem;h;h-=low(h)){
            int v=ix(h);
            if(!(gap[B[v]&4095]&(1<<t)))continue;
            if(v==14&&(rem&(1<<13))&&(B[13]|(1<<13))==(B[14]|(1<<14)))continue;
            pre1[v]=d.seen;seq[n]=v;
            if(append(B,pre1,d,v,q)&&stage1(t,rem^(1<<v),n+1,q))return true;
        }
        return false;
    }
    bool consider(W w){
        int ban=w.h[0]|w.h[1]|w.h[2]|w.h[3];
        vector<pair<int,int>> marks;
        for(int a=w.t&~ban;a;a-=low(a))for(int b=4095&~(ban|w.t);b;b-=low(b)){
            int i=ix(a),j=ix(b);
            if((T[i]&(1<<j))||wt(T[i])!=6||wt(T[j])!=6||wt(T[i]&T[j])!=2)continue;
            marks.emplace_back(i,j);
        }
        if(marks.empty())return false;
        B=T;addwing(B,w,12);
        tw={12};int rem=1<<17;
        for(int i=0;i<4;i++){
            if(i>=w.r&&!w.h[i])tw.push_back(13+i);
            else rem|=1<<(13+i);
        }
        int k=w.cost-58;assert(k==0||k==1);tried[k]++;
        if(!stage1(0,rem,0,{0,0,0}))return false;
        accepted[k]++;
        int id=Wlist.size();Wlist.push_back(w);
        for(auto p:marks)by[p.first][p.second].push_back(id);
        oriented[k]+=marks.size();
        return true;
    }
    void wings(){
        for(int t=1;t<4096;t++)if(gap[t]){
            int d=wt(t);assert(d<=42-e);
            if(d+5<7)continue;
            vector<int> hs;
            for(int h=0;h<4096;h++)if(gap[h]&&cl[4095&~(t|h)]){
                // T outside the union must be a blue clique (at most five).
                assert(wt(h)+d>=7);
                int cost=e+11+3+d+wt(h);
                if(cost<=59){
                    W w{t,1,cost,{h,0,0,0}};
                    bool ok=consider(w);
                    if(ok && cost==58){
                        // Exactly one extra cut edge at 59; the three
                        // blue-to-u singletons are interchangeable here.
                        w.cost++;
                        for(int j=0;j<12;j++)if(gap[1<<j]){
                            w.h[1]=1<<j;consider(w);
                        }
                    }
                }
                if(e+11+2+d+wt(h)+7-d<=59)hs.push_back(h);
            }
            for(size_t a=0;a<hs.size();a++)for(size_t b=a;b<hs.size();b++){
                int cost=e+11+2+d+wt(hs[a])+wt(hs[b]);
                if(cost<=59){
                    assert(cost==59);consider({t,2,cost,{hs[a],hs[b],0,0}});
                }
            }
            // r=0 makes a blue K6. For r>=3, t and every red-to-u
            // singleton cover >=7 T-vertices between them.
            for(int r=3;r<=4;r++)assert(e+11+4-r+d+r*(7-d)>59);
        }
    }
    bool canonical(const W& w,int h){
        for(int j=1;j<4;j++)for(int i=0;i<j;i++)
            if((i<w.r)==(j<w.r)&&w.h[i]==w.h[j]&&(h&(1<<j))&&!(h&(1<<i)))return false;
        return true;
    }
    void joint(){
        for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){
            int cnt[2][2]{};
            for(int a:by[i][j])cnt[0][Wlist[a].cost-58]++;
            for(int a:by[j][i])cnt[1][Wlist[a].cost-58]++;
            for(int a=0;a<2;a++)for(int b=0;b<2;b++)shared[a][b]+=cnt[0][a]&&cnt[1][b];
            if(e!=37)continue;
            for(int a:by[i][j])if(Wlist[a].cost==59)
            for(int b:by[j][i])if(Wlist[b].cost==59){
                const W& l=Wlist[a];const W& r=Wlist[b];pairings++;
                // At (37,59,59) precisely nine blue edges are left.
                // uL,uR,z thus form a red triangle.
                if(!cl[4095&~(l.t|r.t)])continue;
                coverpairs++;
                Row base=T;addwing(base,l,12);addwing(base,r,18);
                edge(base,12,24);edge(base,18,24);
                for(int x=1;x<16;x++)if(canonical(l,x))
                for(int y=1;y<16;y++)if(canonical(r,y)&&(wt(x)-1)*(wt(y)-1)==0){
                    Row g=base;
                    for(int h=0;h<4;h++){
                        if(!(x&(1<<h)))edge(g,24,13+h);
                        if(!(y&(1<<h)))edge(g,24,19+h);
                        if(x&(1<<h))for(int k=0;k<4;k++)if(y&(1<<k))edge(g,13+h,19+k);
                    }
                    assembled++;
                    int sum=0,d6=0,d7=0;bool ok=true;Row red{};
                    for(int v=0;v<25;v++){
                        int d=wt(g[v]);sum+=d;
                        if(d<6)ok=false;
                        if(d==6)d6|=1<<v;
                        if(d==7)d7|=1<<v;
                        red[v]=((1<<25)-1)^g[v]^(1<<v);
                    }
                    assert(sum==180);
                    if(!ok)continue;
                    dsurv++;
                    if(clique(red,(1<<25)-1,5))continue;
                    k5free++;
                    for(int h=0;h<25&&ok;h++)for(int k=0;k<h;k++)if(g[h]&(1<<k))
                        if(!clique(red,red[h]&red[k],3)){ok=false;break;}
                    if(!ok)continue;
                    critical++;
                    if(clique(red,d6,4))continue;
                    for(int h=d7;h;h-=low(h))if(clique(red,red[ix(h)]&d6,3)){ok=false;break;}
                    if(!ok)continue;
                    smin++;sample=g;samplei=i;samplej=j;
                }
            }
        }
    }
};
int main(){
    long long total[2][19]{};
    for(int id=0;id<301;id++){
        Search g;
        for(int i=0;i<12;i++)if(!(cin>>g.T[i]))return 2;
        g.init();g.wings();g.joint();
        long long a[]={1,g.tried[0],g.tried[1],g.accepted[0],g.accepted[1],g.oriented[0],g.oriented[1],
                       g.shared[0][0],g.shared[0][1],g.shared[1][0],g.shared[1][1],
                       g.pairings,g.coverpairs,g.assembled,g.dsurv,g.k5free,g.critical,g.smin,
                       bool(g.smin)};
        for(int j=0;j<19;j++)total[g.e-37][j]+=a[j];
        if(g.smin && total[g.e-37][18]==1){
            cout<<"first survivor: core ID, roots, 25 blue adjacency rows "<<id<<" "<<g.samplei<<" "<<g.samplej;
            for(int d:g.sample)cout<<" "<<d;
            cout<<endl;
        }
        if(id==29||id==300)for(int k=0;k<2;k++)if(total[k][0]){
            cout<<"through "<<id<<" eT "<<37+k<<":";
            for(auto x:total[k])cout<<" "<<x;
            cout<<endl;
        }
    }
}
'''
ordered = sorted(cores,key=lambda x:(x.bit_count(),x))
data = []
for m in ordered:
    row = [0]*12
    for j,(a,b) in enumerate(E):
        if m>>j&1:
            row[a] |= 1<<b
            row[b] |= 1<<a
    data.append(" ".join(map(str,row)))
print("fields: #T, tried58/59, orderable58/59, marked58/59, "
      "shared-core marked-position counts 58/58,58/59,59/58,59/59; "
      "eT37 exact 59/59 wing pairs, pass uL/uR/z triangle, assemblies, "
      "min-degree-six, red-K5-free, all blue edges private, minimum-s>=26, #T with survivor",
      flush=True)
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"wings")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],input="\n".join(data)+"\n",text=True,check=True,timeout=275)
print("elapsed",round(monotonic()-start,2))
```

```python
import itertools, pathlib, shutil, subprocess, tempfile, time
import networkx as nx

work = pathlib.Path(tempfile.mkdtemp(prefix="ramsey25_"))
print("workspace", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U = unsigned;
using H = __uint128_t;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
int te, tm, tn[5], aa[10], bb[10], col[5], cap[5], touch[32], sa;
int w[32], valid[32], sz, ty[32], cost[32], mx[33], cover[33];
vector<array<int,32>> aut;
H unit[32], ah[125];
long long leaves, eligible, solutions;
ofstream out;

bool indep11(U p,int need,const U *g){
    if(need<=1) return p!=0;
    while(pc(p)>=need){
        int i=lb(p); p&=p-1;
        if(indep11(p&~g[i],need-1,g)) return true;
    }
    return false;
}
void finish(int nb,int sb){
    H bh=0;
    for(int i=0;i<10;i++) bh+=unit[bb[i]];
    for(int j=0;j<(int)aut.size();j++){
        if(ah[j]!=ah[0] && sb!=sa) continue;
        H h=0;
        for(int i=0;i<10;i++) h+=unit[aut[j][bb[i]]];
        if(ah[j]==ah[0] && h>bh) return;
        if(sa==sb && (h>ah[0] || (h==ah[0] && ah[j]>bh))) return;
    }
    U g[25]={};
    auto link=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<10;i++){
        for(int j=0;j<10;j++) if(!(aa[i]&bb[j])) link(i,10+j);
        for(int t=0;t<5;t++){
            if(aa[i]>>t&1)link(i,20+t);
            if(bb[i]>>t&1)link(10+i,20+t);
        }
    }
    for(int t=0;t<5;t++)for(int s=t+1;s<5;s++)if(tn[t]>>s&1)link(20+t,20+s);
    int degsum=0;
    for(int i=0;i<25;i++){
        if(pc(g[i])>10)return;
        degsum+=pc(g[i]);
        for(int j=0;j<i;j++){
            if((g[i]>>j)&1){assert(!(g[i]&g[j]));}
            else if(!(g[i]&g[j]))return;
        }
    }
    assert(degsum>=240);
    if(indep11((1u<<25)-1,11,g))return;
    solutions++;
    out<<tm;
    for(int x:aa)out<<' '<<x;
    for(int x:bb)out<<' '<<x;
    out<<'\n';
}
void genB(int start,int n,int s,int budget,int used){
    if(s>=sa && used==31)finish(n,s);
    if(n==9 || (used|cover[start])!=31 || s+(9-n)*mx[start]<sa)return;
    for(int k=start;k<sz;k++){
        int y=ty[k];
        if(cost[k]>budget || s+(9-n)*mx[k]<sa)continue;
        bool ok=true;
        for(int z=y;z;z&=z-1)if(!cap[lb(z)]){ok=false;break;}
        if(!ok)continue;
        for(int z=y;z;z&=z-1)--cap[lb(z)];
        bb[n]=y;
        genB(k,n+1,s+w[y],budget-cost[k],used|y);
        bb[n]=0;
        for(int z=y;z;z&=z-1)++cap[lb(z)];
    }
}
void sideA(int sum){
    leaves++;
    for(int t=0;t<5;t++){
        cap[t]=10-pc(tn[t])-pc(col[t]);
        if(!col[t] || cap[t]<1)return;
    }
    int budget=sum+te-20;
    touch[0]=0;
    for(int y=1;y<32;y++){
        touch[y]=touch[y&(y-1)]|col[lb(y)];
        if(valid[y] && pc(touch[y])<w[y])return;
    }
    sz=0;int cheap[5]={99,99,99,99,99};
    for(int y=1;y<32;y++)if(valid[y]){
        int c=pc(touch[y])-w[y];
        if(c>budget)continue;
        bool ok=true;
        for(int t=0;t<5;t++)if(!(y>>t&1) && !(tn[t]&y) && !(col[t]&~touch[y]))ok=false;
        if(!ok)continue;
        ty[sz]=y;cost[sz++]=c;
        for(int z=y;z;z&=z-1)cheap[lb(z)]=min(cheap[lb(z)],c);
    }
    int ub=0;
    for(int t=0;t<5;t++){
        if(cheap[t]>budget)return;
        ub+=min(cap[t], cheap[t]?budget/cheap[t]:9);
    }
    if(ub<sum)return;
    mx[sz]=cover[sz]=0;
    for(int k=sz-1;k>=0;k--){
        mx[k]=max(mx[k+1],w[ty[k]]);
        cover[k]=cover[k+1]|ty[k];
    }
    // A second incidence bound accounts for the shared defect budget.
    int dp[6]={};
    for(int n=0;n<9;n++){
        int old[6];copy(dp,dp+6,old);
        for(int c=0;c<=budget;c++)for(int k=0;k<sz;k++)
            if(cost[k]<=c)dp[c]=max(dp[c],old[c-cost[k]]+w[ty[k]]);
    }
    if(dp[budget]<sum)return;
    sa=sum;eligible++;genB(0,0,0,budget,0);
}
int suf[33];
void genA(int i,int low,int sum){
    if(sum>25-te || sum+(10-i)*suf[low]<20-te)return;
    if(i==10){sideA(sum);return;}
    for(int x=low;x<32;x++)if(valid[x]){
        int ns=sum+w[x];
        if(ns>25-te || ns+(9-i)*suf[x]<20-te)continue;
        H target=ah[0]+unit[x];
        bool ok=true;
        for(size_t j=1;j<aut.size();j++)
            if(ah[j]+unit[aut[j][x]]>target){ok=false;break;}
        if(!ok)continue;
        aa[i]=x;
        for(size_t j=0;j<aut.size();j++)ah[j]+=unit[aut[j][x]];
        for(int z=x;z;z&=z-1)col[lb(z)]|=1<<i;
        genA(i+1,x,ns);
        for(int z=x;z;z&=z-1)col[lb(z)]^=1<<i;
        for(size_t j=0;j<aut.size();j++)ah[j]-=unit[aut[j][x]];
    }
}
int main(int argc,char**argv){
    tm=stoi(argv[1]);out.open(argv[2]);
    int k=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(tm>>k&1){
        tn[i]|=1<<j;tn[j]|=1<<i;te++;
    }
    array<int,5> p={0,1,2,3,4};
    do{
        array<int,32> f={};
        for(int x=1;x<32;x++)f[x]=f[x&(x-1)]|1<<p[lb(x)];
        bool ok=true;
        for(int i=0;i<5;i++)if(f[tn[i]]!=tn[p[i]])ok=false;
        if(ok)aut.push_back(f);
    }while(next_permutation(p.begin(),p.end()));
    for(int x=31;x>=0;x--){
        unit[x]=H(1)<<(4*(31-x));w[x]=pc(x);valid[x]=1;
        for(int z=x;z;z&=z-1)if(tn[lb(z)]&x)valid[x]=0;
        suf[x]=max(suf[x+1],valid[x]?w[x]:0);
    }
    for(size_t j=0;j<aut.size();j++)ah[j]=unit[0];
    genA(1,0,0);
    cout<<tm<<" "<<te<<" "<<aut.size()<<" "<<leaves<<" "<<eligible<<" "<<solutions<<endl;
}
'''
cpp = work / "graphs.cpp"
cpp.write_text(src)
exe = work / "graphs"
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler; use a Python implementation in the next run."
subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
pairs = list(itertools.combinations(range(5), 2))
reps = sorted((sum((1<<i) for i,e in enumerate(pairs) if g.has_edge(*e))
               for g in nx.graph_atlas_g() if len(g)==5 and not any(nx.triangles(g).values())),
              key=lambda x:(-x.bit_count(),x))
print("T representatives",reps,flush=True)
print("Tmask edges |Aut| canonical_A_leaves A_passing_bounds surviving_marked_graphs",flush=True)
deadline = time.monotonic()+265
for mask in reps:
    if time.monotonic()>=deadline: break
    try:
        r=subprocess.run([str(exe),str(mask),str(work/f"{mask}.txt")],capture_output=True,
                         text=True,check=True,timeout=deadline-time.monotonic())
    except subprocess.TimeoutExpired:
        print("INCOMPLETE Tmask",mask,flush=True)
        break
    print(r.stdout.strip(),flush=True)
    (work/f"{mask}.done").touch()
```

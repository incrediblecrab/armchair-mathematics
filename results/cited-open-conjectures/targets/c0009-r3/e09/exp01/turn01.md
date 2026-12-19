```python
import itertools as it
import networkx as nx
import pathlib, shutil, subprocess, tempfile, time

work = pathlib.Path(tempfile.mkdtemp(prefix="p10triangle-", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int r,q,capB,h,ex,lim,Y[5],a[9],b[9],hits[32],costB[32],cx[5],incB[5];
long long As,leaves,passed;
vector<int> ind,types;
vector<array<int,32>> perms;
bool bigIndependent(const U *g,U pool,int need){
    while(pc(pool)>=need){
        if(need<=1)return true;
        int i=__builtin_ctz(pool);pool&=pool-1;
        if(bigIndependent(g,pool&~g[i],need-1))return true;
    }
    return false;
}
void check(){
    ++leaves;
    U g[22]={};
    auto join=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<r;i++)for(int j=0;j<i;j++)if(Y[i]>>j&1)join(i,j);
    for(int i=0;i<q;i++){
        for(int x=0;x<r;x++)if(a[i]>>x&1)join(r+i,x);
        for(int j=0;j<9;j++)if(!(a[i]&b[j]))join(r+i,r+q+j);
    }
    for(int j=0;j<9;j++)for(int x=0;x<r;x++)if(b[j]>>x&1)join(r+q+j,x);
    U nines=0;
    for(int i=0;i<22;i++){
        int d=pc(g[i]);if(d>9)return;
        if(d==9)nines|=1u<<i;
    }
    if(r==5)for(int i=0;i<22;i++)if((nines>>i&1)&&(nines&g[i]))return;
    for(int i=0;i<22;i++)for(int j=0;j<i;j++)
        if(!(g[i]>>j&1)&&!(g[i]&g[j]))return;
    if(bigIndependent(g,(1u<<22)-1,10))return;
    ++passed;
    cout<<r<<" "<<h;
    for(int i=0;i<q;i++)cout<<" "<<a[i];
    for(int j=0;j<9;j++)cout<<" "<<b[j];
    cout<<"\n";
}
void genB(int k,int st,int budget,int sum,int sumA){
    if(k==9){
        if(r==4&&sum<sumA)return;
        check();return;
    }
    for(int j=st;j<(int)types.size();j++){
        int t=types[j],cost=costB[t];
        // Sorted by cost: all remaining entries are at least this expensive.
        if(cost*(9-k)>budget)break;
        bool ok=true;
        for(int x=0;x<r;x++)if((t>>x&1)&&cx[x]+incB[x]>=9)ok=false;
        if(!ok)continue;
        b[k]=t;
        for(int x=0;x<r;x++)incB[x]+=t>>x&1;
        genB(k+1,j,budget-cost,sum+pc(t),sumA);
        for(int x=0;x<r;x++)incB[x]-=t>>x&1;
    }
}
void finishA(int sum){
    int e=ex+sum;
    if(e+(9*capB)<91)return;
    for(int t:ind){
        int n=0;for(int i=0;i<q;i++)n+=!(t&a[i]);
        hits[t]=n;
        if(n+pc(t)>9)return;
    }
    for(auto &p:perms){
        array<int,9> z{};
        for(int i=0;i<q;i++)z[i]=p[a[i]];
        sort(z.begin(),z.begin()+q);
        if(lexicographical_compare(z.begin(),z.begin()+q,a,a+q))return;
    }
    ++As;
    for(int x=0;x<r;x++)cx[x]=pc(Y[x])+q-hits[1<<x];
    types.clear();
    for(int t:ind){
        int d=hits[t]+pc(t);
        if(d>capB||(costB[t]=capB-d)>e+9*capB-91)continue;
        // A B-vertex needs a common neighbor for every absent edge to X.
        bool ok=true;
        for(int x=0;x<r;x++)if(!(t>>x&1)&&!(Y[x]&t)){
            bool covered=false;
            for(int i=0;i<q;i++)if(!(t&a[i])&&(a[i]>>x&1))covered=true;
            if(!covered){ok=false;break;}
        }
        if(ok)types.push_back(t);
    }
    if(find(types.begin(),types.end(),0)==types.end())return;
    sort(types.begin(),types.end(),[](int s,int t){
        return costB[s]!=costB[t]?costB[s]<costB[t]:s<t;
    });
    b[0]=0;
    genB(1,0,e+capB*9-91-costB[0],0,sum);
}
void genA(int k,int st,int sum){
    if(sum+ex>lim)return;
    if(k==q){finishA(sum);return;}
    for(int j=st;j<(int)ind.size();j++){
        a[k]=ind[j];genA(k+1,j,sum+pc(a[k]));
    }
}
int main(int argc,char**argv){
    r=atoi(argv[1]);h=atoi(argv[2]);q=22-r-9;capB=q;
    int bit=0;
    for(int i=0;i<r;i++)for(int j=0;j<i;j++,bit++)if(h>>bit&1){
        Y[i]|=1<<j;Y[j]|=1<<i;ex++;
    }
    // e(X)+incA <=18 by swapping equal sides; for r=5 use
    // e(X)+incB >=91-9*8 and incA+incB+2e(X)<=45.
    lim=r==4?18:26;
    for(int t=0;t<(1<<r);t++){
        bool ok=true;for(int x=0;x<r;x++)if((t>>x&1)&&(Y[x]&t))ok=false;
        if(ok)ind.push_back(t);
    }
    vector<int> p(r);for(int x=0;x<r;x++)p[x]=x;
    while(next_permutation(p.begin(),p.end())){
        array<int,32> f{};
        for(int t=1;t<(1<<r);t++)f[t]=f[t&(t-1)]|(1<<p[__builtin_ctz(t)]);
        bool ok=true;for(int x=0;x<r;x++)if(f[Y[x]]!=Y[p[x]])ok=false;
        if(ok)perms.push_back(f);
    }
    a[0]=0;genA(1,0,0);
    cerr<<"A="<<As<<" leaves="<<leaves<<" accepted="<<passed<<"\n";
}
'''
compiler = shutil.which("c++") or shutil.which("g++")
if not compiler:
    print("NO C++ COMPILER")
else:
    (work/"enum.cpp").write_text(src)
    subprocess.run([compiler,"-O3","-std=c++17",str(work/"enum.cpp"),"-o",str(work/"enum")],check=True)
    jobs = []
    for r in (4,5):
        pairs = [(j,i) for i in range(r) for j in range(i)]
        for G in nx.graph_atlas_g():
            if len(G)==r and not any(nx.triangles(G).values()):
                jobs.append((r,sum(1<<k for k,ij in enumerate(pairs) if G.has_edge(*ij))))
    (work/"jobs").write_text("".join(f"{r} {h}\n" for r,h in jobs))
    print("JOBS",jobs,flush=True)
    for r,h in [job for job in jobs if job[0]==4]:
        start=time.monotonic()
        with (work/f"{r}-{h}.raw").open("w") as out:
            z=subprocess.run([str(work/"enum"),str(r),str(h)],stdout=out,stderr=subprocess.PIPE,text=True,timeout=100,check=True)
        print(r,h,z.stderr.strip(),"seconds",round(time.monotonic()-start,2),flush=True)
```

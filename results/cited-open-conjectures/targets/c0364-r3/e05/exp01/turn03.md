```python
# Exhaust parity classes, rather than sampling boundaries.  For a lower
# bound l on RH, every zero-boundary d == H (mod 2) with Rd >= -l gives
# a distinct integral base hive (H+d)/2.  Balance at an interior vertex
# gives three exact two-against-two equations on rhombus slacks. Branch
# when l violates one: every actual hive must increase one of two slacks.
# Search limits leave a class OPEN; no upper bound on actual H is assumed.
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
constexpr int N=9, M=86, D=22, INF=1000000, P=1009;
int n,dim,m,ix[N][N],ed[46][46],up[N][N],le[N][N],ri[N][N];
int permut[6][D],inv[P],bits,limit_nodes,limit_level,nodes;
int maxdepth,found,work,V[N][N],rootcount;
long long splits,prune4,prunek,contradictions;
struct Edge { int v[4]; unsigned mask; } E[M];
struct Box { array<int,M> l{},h{}; };
struct Level { int a[N],b[N],u[N],sa[N],sb[N]; } F[N];
vector<array<int,4>> eqs;
int pt(int k,int i){return k*(k+1)/2+i;}
int add(int k,int i,int h,int j,int a,int b,int c,int d){
    int u=pt(k,i),v=pt(h,j);
    ed[u][v]=ed[v][u]=m;
    E[m]={{ix[k][i],ix[h][j],ix[a][b],ix[c][d]},0};
    for(int t:E[m].v) if(t>=0) E[m].mask|=1u<<t;
    return m++;
}
void init(int side){
    n=side;dim=m=0;eqs.clear();
    for(auto &r:ix) for(int &j:r) j=-1;
    for(int k=2;k<n;k++)for(int i=1;i<k;i++)ix[k][i]=dim++;
    for(int k=0;k<=n-2;k++)for(int i=0;i<=k;i++)
        up[k][i]=add(k+1,i,k+1,i+1,k,i,k+2,i+1);
    for(int k=1;k<n;k++)for(int i=0;i<k;i++){
        le[k][i]=add(k,i+1,k+1,i+1,k,i,k+1,i+2);
        ri[k][i]=add(k,i,k+1,i+1,k,i+1,k+1,i);
    }
    const int dx[]={1,0,-1,-1,0,1},dy[]={0,1,1,0,-1,-1};
    for(int k=2;k<n;k++)for(int i=1;i<k;i++){
        int e[6];
        for(int j=0;j<6;j++)
            e[j]=ed[pt(k,i)][pt(k+dx[j]+dy[j],i+dx[j])];
        for(int j=0;j<3;j++)
            eqs.push_back({e[j],e[(j+1)%6],e[j+3],e[(j+4)%6]});
        int t[]={i,k-i,n-k},a[]={0,1,2},s=0;
        do{
            int x=t[a[0]],y=t[a[1]];
            permut[s++][ix[k][i]]=ix[x+y][x];
        }while(next_permutation(a,a+3));
    }
}
void row(const Box&,int);
void fillrow(const Box &w,int k,int i){
    if(found>=4 || ++work>25000)return;
    const auto &f=F[k];
    if(i==k){
        int delta=-V[k][i-1];
        if(f.a[i-1]<=delta && delta<=f.b[i-1])row(w,k-1);
        return;
    }
    int low=max(V[k][i-1]+f.a[i-1],-f.sb[i]);
    int high=min({V[k][i-1]+f.b[i-1],-f.sa[i],f.u[i]});
    low+=((low&1)!=((bits>>ix[k][i])&1));
    for(int z=low;z<=high && found<4 && work<=25000;z+=2){
        V[k][i]=z;fillrow(w,k,i+1);
    }
}
void row(const Box &w,int k){
    auto &f=F[k];
    for(int i=0;i<=k;i++)
        f.u[i]=(k+2<=n ? V[k+1][i]+V[k+1][i+1]-V[k+2][i+1]+w.l[up[k][i]] : INF);
    if(f.u[0]<0 || f.u[k]<0)return;
    if(k==0){++found;return;}
    f.sa[k]=f.sb[k]=0;
    for(int i=k-1;i>=0;i--){
        f.a[i]=V[k+1][i+2]-V[k+1][i+1]-w.l[le[k][i]];
        f.b[i]=V[k+1][i+1]-V[k+1][i]+w.l[ri[k][i]];
        if(f.a[i]>f.b[i])return;
        f.sa[i]=f.sa[i+1]+f.a[i];f.sb[i]=f.sb[i+1]+f.b[i];
    }
    if(f.sa[0]<=0 && f.sb[0]>=0)fillrow(w,k,1);
}
bool kernel_certificate(const Box &w){
    // Use modular arithmetic to propose a kernel vector, but prune ONLY
    // after checking a nonzero vector against all potential tight rows over Z.
    int A[D][D]={},rank=0;
    for(int j=0;j<m;j++)if(!w.l[j]){
        int b[D]={};
        for(int t=0;t<4;t++)if(E[j].v[t]>=0)b[E[j].v[t]]+=(t<2?1:-1);
        for(int k=0;k<dim;k++){
            int v=(b[k]%P+P)%P;if(!v)continue;
            if(A[k][k]){
                for(int s=k+1;s<dim;s++)b[s]=(b[s]-v*A[k][s])%P;
            }else{
                A[k][k]=1;
                for(int s=k+1;s<dim;s++)A[k][s]=((b[s]%P+P)*inv[v])%P;
                ++rank;break;
            }
        }
        if(rank==dim)return false;
    }
    for(int q=0;q<dim;q++)if(!A[q][q]){
        int z[D]={};z[q]=1;
        for(int k=dim-1;k>=0;k--)if(A[k][k]){
            int y=0;
            for(int s=k+1;s<dim;s++)y-=A[k][s]*z[s];
            y=(y%P+P)%P;z[k]=(y>P/2?y-P:y);
        }
        bool ok=true;
        for(int j=0;j<m && ok;j++)if(!w.l[j]){
            int y=0;
            for(int t=0;t<4;t++)if(E[j].v[t]>=0)y+=(t<2?1:-1)*z[E[j].v[t]];
            ok=(y==0);
        }
        if(ok)return true;
    }
    return false;
}
int witness_count;
array<int,M> witness;
int dfs(Box w,int depth,bool testkernel){
    if(++nodes>limit_nodes)return 1;
    maxdepth=max(maxdepth,depth);
    found=work=0;row(w,n-1);
    if(depth==0)rootcount=(work>25000 && found<4 ? -1:found);
    if(found>=4){++prune4;return 0;}
    if(testkernel && kernel_certificate(w)){++prunek;return 0;}
    int a=-1,b=-1,step=0,other=0,score=10000000;
    bool violated=false;
    for(auto e:eqs){
        int x=e[0],y=e[1],u=e[2],v=e[3];
        int delta=w.l[u]+w.l[v]-w.l[x]-w.l[y];
        if(delta==0)continue;
        if(delta<0){swap(x,u);swap(y,v);delta=-delta;}
        violated=true;
        int rx=w.h[x]-w.l[x], ry=w.h[y]-w.l[y];
        if(rx+ry<delta){++contradictions;return 0;}
        if(rx<ry){swap(x,y);swap(rx,ry);}
        int sx,sy;
        if(ry<delta){
            sx=delta-ry;sy=0;
        }else{
            sx=2*((delta/2+1)/2);sy=delta-sx+2;
        }
        if(w.l[x]+sx>limit_level || (sy && w.l[y]+sy>limit_level))continue;
        int priority=(sy?10000:0)+100*max(w.l[x]+sx,sy?w.l[y]+sy:0)
                      +(sy?min(w.l[x],w.l[y]):0);
        if(priority<score){score=priority;a=x;b=y;step=sx;other=sy;}
    }
    if(a<0){
        if(violated)return 2;
        witness_count=(work>25000?-1:found);witness=w.l;
        return 3;
    }
    if(!other){bool fresh=w.l[a]==0;w.l[a]+=step;return dfs(w,depth+1,fresh);}
    ++splits;
    Box first=w;
    first.l[a]+=step;
    int status=dfs(first,depth+1,w.l[a]==0);
    if(status)return status;
    w.h[a]=min(w.h[a],w.l[a]+step-2);
    bool fresh=w.l[b]==0;w.l[b]+=other;
    return dfs(w,depth+1,fresh);
}
int main(){
    inv[1]=1;for(int z=2;z<P;z++)inv[z]=P-(P/z)*inv[P%z]%P;
    for(int side:{7,8}){
        init(side);
        vector<unsigned char> seen(1<<dim);
        vector<pair<int,int>> reps;
        for(int u=1;u<(1<<dim);u++)if(!seen[u]){
            int size=0;
            for(int p=0;p<6;p++){
                int v=0;
                for(int j=0;j<dim;j++)if(u&(1<<j))v|=1<<permut[p][j];
                if(!seen[v]){seen[v]=1;++size;}
            }
            reps.emplace_back(u,size);
        }
        mt19937 gen(731803+side);
        shuffle(reps.begin(),reps.end(),gen);
        cout<<"rank "<<side<<" nonzero parity orbits "<<reps.size()<<endl;
        if(side==8 && reps.size()>24000)reps.resize(24000);
        vector<pair<int,int>> todo=reps;
        long long closed=0,closedOrbits=0;
        auto start=Clock::now();
        for(int pass=0;pass<2 && !todo.empty();pass++){
            limit_nodes=pass?8000:450;
            limit_level=pass?13:7;
            int classes[5]={},patterns[5]={},baseHist[6]={},openprints=0;
            long long calls=0;
            maxdepth=0;splits=prune4=prunek=contradictions=0;
            vector<pair<int,int>> open;
            for(auto item:todo){
                if(chrono::duration<double>(Clock::now()-start).count()>
                     (pass?103.0:74.0)){
                    ++classes[4];patterns[4]+=item.second;open.push_back(item);continue;
                }
                bits=item.first;nodes=0;Box w;w.h.fill(INF);
                for(int j=0;j<m;j++)
                    w.l[j]=__builtin_parity(E[j].mask & static_cast<unsigned>(bits));
                int status=dfs(w,0,true);
                calls+=nodes;++classes[status];patterns[status]+=item.second;
                baseHist[rootcount+1]+=item.second;
                if(!status){closed+=item.second;++closedOrbits;}
                else{
                    open.push_back(item);
                    if(status==3 && openprints++<5){
                        cout<<"BALANCED_RECHECK rank "<<n<<" mask "<<bits
                            <<" corrections/cap "<<witness_count<<" slacks";
                        for(int j=0;j<m;j++)cout<<" "<<witness[j];
                        cout<<endl;
                    }
                }
            }
            cout<<"rank/pass "<<n<<"/"<<pass
                <<" status order [excluded,node-limit,level-limit,balanced-recheck,time-limit]\n"
                <<"orbits";for(int v:classes)cout<<" "<<v;
            cout<<"\nparities";for(int v:patterns)cout<<" "<<v;
            cout<<"\nroot corrections [-unknown,0,1,2,3,>=4]";
            for(int v:baseHist)cout<<" "<<v;
            cout<<"\nvisited "<<calls<<" splits "<<splits<<" four-point leaves "<<prune4
                <<" kernel leaves "<<prunek<<" balance contradictions "<<contradictions
                <<" maxdepth "<<maxdepth<<" cumulative excluded "<<closed<<" parities, "
                <<closedOrbits<<" orbits\nfirst open masks";
            for(int j=0;j<min(16,(int)open.size());j++)cout<<" "<<open[j].first;
            cout<<endl;
            todo.swap(open);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    source = Path(td)/"balance.cc"
    exe = Path(td)/"balance"
    source.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("No C++ compiler; balance experiment did not run.")
    else:
        subprocess.run([cc,"-O3","-std=c++17",str(source),"-o",str(exe)],check=True)
        subprocess.run([os.fspath(exe)],check=True,timeout=240)
```

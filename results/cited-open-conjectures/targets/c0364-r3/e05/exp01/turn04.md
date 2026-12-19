```python
# Full rank-8 sweep in resumable batches. All exclusions use integer
# arithmetic. A resource limit records an open orbit, never an exclusion.
import pathlib, shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using U=uint32_t;
using W=uint64_t;
constexpr int N=8,D=21,M=84,INF=30000,P=1009;
int id[9][9],edge[45][45],up[9][9],le[9][9],ri[9][9],perm6[6][D];
int val[9][9],par[9][9],invp[P],m,rep,found,work,nodes,lim,budget;
long long visits,leaf4,leafK,leafC,cachehits;
Clock::time_point deadline;
struct Rh {U p,q;int v[4];} R[M];
vector<array<int,4>> eqs;
struct Box {array<short,M> l{},h{};W z[2]={0,0};};
struct Layer {int dl[9],du[9],lo[9],hi[9];} L[9];
struct Cache {W a=~W(0),b=~W(0);int result=0;} cache[65536];
array<short,M> witness;
int wc;
int pt(int k,int i){return k*(k+1)/2+i;}
int add(int k,int i,int h,int j,int a,int b,int c,int d){
    int u=pt(k,i),v=pt(h,j);
    edge[u][v]=edge[v][u]=m;
    auto &r=R[m];
    int s[]={id[k][i],id[h][j],id[a][b],id[c][d]};
    for(int t=0;t<4;t++){
        r.v[t]=s[t];
        if(s[t]>=0)(t<2?r.p:r.q)|=U(1)<<s[t];
    }
    return m++;
}
void init(){
    for(auto &a:id)for(auto &v:a)v=-1;
    int j=0;
    for(int k=2;k<N;k++)for(int i=1;i<k;i++)id[k][i]=j++;
    for(int k=0;k<N-1;k++)for(int i=0;i<=k;i++)
        up[k][i]=add(k+1,i,k+1,i+1,k,i,k+2,i+1);
    for(int k=1;k<N;k++)for(int i=0;i<k;i++){
        le[k][i]=add(k,i+1,k+1,i+1,k,i,k+1,i+2);
        ri[k][i]=add(k,i,k+1,i+1,k,i+1,k+1,i);
    }
    if(j!=D || m!=M)abort();
    int dx[]={1,0,-1,-1,0,1},dy[]={0,1,1,0,-1,-1};
    for(int k=2;k<N;k++)for(int i=1;i<k;i++){
        int e[6];
        for(int s=0;s<6;s++)
            e[s]=edge[pt(k,i)][pt(k+dx[s]+dy[s],i+dx[s])];
        for(int s=0;s<3;s++)eqs.push_back({e[s],e[(s+1)%6],e[s+3],e[(s+4)%6]});
        int t[]={i,k-i,N-k},a[]={0,1,2},s=0;
        do{
            int x=t[a[0]],y=t[a[1]];
            perm6[s++][id[k][i]]=id[x+y][x];
        }while(next_permutation(a,a+3));
    }
    invp[1]=1;for(int z=2;z<P;z++)invp[z]=P-(P/z)*invp[P%z]%P;
}
void row(const Box&,int);
void place(const Box &w,int k,int i){
    if(found==4 || ++work>budget)return;
    const auto &f=L[k];
    if(i==k){row(w,k-1);return;}
    int low=max(val[k][i-1]+f.dl[i-1],f.lo[i]);
    int high=min(val[k][i-1]+f.du[i-1],f.hi[i]);
    for(int z=low;z<=high && found<4 && work<=budget;z+=2){
        val[k][i]=z;place(w,k,i+1);
    }
}
void row(const Box &w,int k){
    auto &f=L[k]; auto &b=val[k+1];
    if(k==0){
        if(b[0]+b[1]+w.l[up[0][0]]>=val[2][1])++found;
        return;
    }
    f.lo[k]=f.hi[k]=0;
    if(k+2<=N && b[k]+b[k+1]+w.l[up[k][k]]<val[k+2][k+1])return;
    for(int i=k-1;i>=0;i--){
        int a=b[i+2]-b[i+1]-w.l[le[k][i]];
        int c=b[i+1]-b[i]+w.l[ri[k][i]];
        int p=par[k][i]^par[k][i+1];
        a+=(a&1)^p;c-=(c&1)^p;
        if(a>c)return;
        f.dl[i]=a;f.du[i]=c;
        f.lo[i]=f.lo[i+1]-c;
        int hi=f.hi[i+1]-a;
        if(k+2<=N){
            int u=b[i]+b[i+1]+w.l[up[k][i]]-val[k+2][i+1];
            u-=(u&1)^par[k][i];hi=min(hi,u);
        }
        f.hi[i]=hi;
        if(f.lo[i]>hi)return;
    }
    if(f.lo[0]<=0 && f.hi[0]>=0)place(w,k,1);
}
int dot(U a,U b,U c,U d){
    return __builtin_popcount((a&c)|(b&d))-__builtin_popcount((a&d)|(b&c));
}
bool kernel_large(const Box &w){
    int A[D][D]={};
    for(int j=0;j<M;j++)if(!w.l[j]){
        int b[D]={};
        for(int t=0;t<4;t++)if(R[j].v[t]>=0)b[R[j].v[t]]=(t<2?1:-1);
        for(int k=0;k<D;k++){
            int v=(b[k]%P+P)%P;if(!v)continue;
            if(A[k][k]){
                for(int s=k+1;s<D;s++)b[s]=(b[s]-v*A[k][s])%P;
            }else{
                A[k][k]=1;
                for(int s=k+1;s<D;s++)A[k][s]=((b[s]%P+P)*invp[v])%P;
                break;
            }
        }
    }
    for(int q=0;q<D;q++)if(!A[q][q]){
        int z[D]={};z[q]=1;
        for(int k=D-1;k>=0;k--)if(A[k][k]){
            int y=0;for(int s=k+1;s<D;s++)y-=A[k][s]*z[s];
            y=(y%P+P)%P;z[k]=(y>P/2?y-P:y);
        }
        bool ok=true;
        for(int j=0;j<M && ok;j++)if(!w.l[j]){
            int y=0;
            for(int t=0;t<4;t++)if(R[j].v[t]>=0)y+=(t<2?1:-1)*z[R[j].v[t]];
            ok=(y==0);
        }
        if(ok)return true;
    }
    return false;
}
bool kernel_raw(const Box &w){
    U a[D]={},b[D]={};
    int rank=0;
    for(int s=0;s<2;s++)for(W ww=w.z[s];ww;ww&=ww-1){
        int j=64*s+__builtin_ctzll(ww);
        U p=R[j].p,q=R[j].q;
        while(p|q){
            int k=__builtin_ctz(p|q);
            if(!a[k]){
                if(q&(U(1)<<k))swap(p,q);
                a[k]=p;b[k]=q;
                if(++rank==D)return false;
                break;
            }
            U u=a[k],v=b[k];
            if(p&(U(1)<<k))swap(u,v);
            U z=~(p|q),t=~(u|v);
            U np=(p&t)|(u&z)|(q&v);
            q=(q&t)|(v&z)|(p&u);p=np;
        }
    }
    for(int j=0;j<D;j++)if(!a[j]){
        U p=U(1)<<j,q=0;
        for(int k=D-1;k>=0;k--)if(a[k]){
            int v=(30-dot(a[k],b[k],p,q))%3;
            if(v==1)p|=U(1)<<k;else if(v==2)q|=U(1)<<k;
        }
        bool ok=true;
        for(int s=0;s<2 && ok;s++)for(W ww=w.z[s];ww;ww&=ww-1){
            auto &r=R[64*s+__builtin_ctzll(ww)];
            if(dot(r.p,r.q,p,q)){ok=false;break;}
        }
        if(ok)return true;
    }
    return kernel_large(w);
}
bool kernel(const Box &w){
    W t=w.z[0]^(w.z[1]*0x9e3779b97f4a7c15ULL);
    t^=t>>30;t*=0xbf58476d1ce4e5b9ULL;t^=t>>27;
    auto &v=cache[t&65535];
    if(v.a==w.z[0] && v.b==w.z[1]){++cachehits;return v.result;}
    v={w.z[0],w.z[1],int(kernel_raw(w))};return v.result;
}
bool raise(Box &w,int j,int amount){
    bool fresh=w.l[j]==0;
    w.l[j]+=amount;
    if(fresh)w.z[j/64]&=~(W(1)<<(j%64));
    return fresh;
}
int dfs(Box w,bool test){
    ++visits;
    if(++nodes>lim)return 1;
    if((nodes&511)==0 && Clock::now()>deadline)return 4;
    found=work=0;row(w,N-1);
    if(found>=4){++leaf4;return 0;}
    if(test && kernel(w)){++leafK;return 0;}
    int a=-1,b=-1,sx=0,sy=0,score=100000000;
    bool violated=false;
    for(auto e:eqs){
        int x=e[0],y=e[1],u=e[2],v=e[3];
        int delta=w.l[u]+w.l[v]-w.l[x]-w.l[y];
        if(!delta)continue;
        if(delta<0){swap(x,u);swap(y,v);delta=-delta;}
        violated=true;
        int rx=w.h[x]==INF?INF:w.h[x]-w.l[x];
        int ry=w.h[y]==INF?INF:w.h[y]-w.l[y];
        if(rx+ry<delta){++leafC;return 0;}
        if(rx<ry){swap(x,y);swap(rx,ry);}
        int ax,ay;
        if(ry<delta){ax=delta-ry;ay=0;}
        else{ax=2*((delta/2+1)/2);ay=delta-ax+2;}
        if(w.l[x]+ax>25 || (ay && w.l[y]+ay>25))continue;
        int pri=(ay?10000:0)+100*max(w.l[x]+ax,ay?w.l[y]+ay:0)
                +(ay?min(w.l[x],w.l[y]):0);
        if(pri<score){score=pri;a=x;b=y;sx=ax;sy=ay;}
    }
    if(a<0){
        if(violated)return 2;
        witness=w.l;wc=work>budget?-1:found;return 3;
    }
    if(!sy){bool t=raise(w,a,sx);return dfs(w,t);}
    Box first=w;bool t=raise(first,a,sx);
    int status=dfs(first,t);if(status)return status;
    w.h[a]=min<int>(w.h[a],w.l[a]+sx-2);
    t=raise(w,b,sy);return dfs(w,t);
}
int main(int argc,char **argv){
    if(argc!=5)return 2;
    init();int first=atoi(argv[1]);double secs=atof(argv[2]);
    lim=atoi(argv[3]);budget=30000;
    vector<unsigned char> seen(1<<D);
    vector<pair<int,int>> reps;
    for(int u=1;u<(1<<D);u++)if(!seen[u]){
        int size=0;
        for(int s=0;s<6;s++){
            int v=0;
            for(U t=u;t;t&=t-1)v|=1<<perm6[s][__builtin_ctz(t)];
            if(!seen[v]){seen[v]=1;++size;}
        }
        reps.emplace_back(u,size);
    }
    if(reps.size()!=351615)abort();
    // Library-independent Fisher-Yates order, seed 731804.
    mt19937 gen(731804);
    for(int i=int(reps.size())-1;i>0;i--)swap(reps[i],reps[gen()%(i+1)]);
    auto start=Clock::now();
    deadline=start+chrono::milliseconds(int(1000*secs));
    ofstream opens(argv[4],ios::app);
    if(!opens)return 2;
    long long closed=0,covered=0;int done=0,op=0,examples=0,idx=first;
    for(;idx<(int)reps.size() && Clock::now()<deadline;idx++){
        auto [mask,size]=reps[idx];rep=mask;nodes=0;
        for(int k=2;k<N;k++)for(int i=1;i<k;i++)par[k][i]=(rep>>id[k][i])&1;
        Box w;w.h.fill(INF);
        for(int j=0;j<M;j++){
            w.l[j]=__builtin_parity((R[j].p|R[j].q)&U(rep));
            if(!w.l[j])w.z[j/64]|=W(1)<<(j%64);
        }
        int status=dfs(w,true);
        if(status==4)break;
        ++done;covered+=size;
        if(!status)closed+=size;
        else{
            ++op;opens<<idx<<" "<<mask<<" "<<size<<" "<<status<<"\n";
            if(examples++<16 || status==3){
                cout<<"OPEN "<<idx<<" "<<mask<<" "<<size<<" "<<status;
                if(status==3){cout<<" count "<<wc<<" slacks";for(auto h:witness)cout<<" "<<h;}
                cout<<endl;
            }
        }
    }
    cout<<"RANK8 indices ["<<first<<","<<idx<<") of "<<reps.size()
        <<" examined orbits "<<done<<" parities "<<covered
        <<" excluded orbits "<<done-op<<" parities "<<closed<<" open "<<op
        <<" nodes "<<visits<<" leaves [4,ker,contr] "<<leaf4<<" "<<leafK<<" "<<leafC
        <<" rank-cache hits "<<cachehits<<" seconds "
        <<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
'''
folder = pathlib.Path(tempfile.mkdtemp(prefix="hive8-sweep-",dir=".")).resolve()
cc = shutil.which("c++") or shutil.which("g++")
if cc is None:
    print("No compiler; sweep not run.")
else:
    (folder/"sweep.cc").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3","-mpopcnt",str(folder/"sweep.cc"),
                    "-o",str(folder/"sweep")],check=True)
    print("Resume directory",folder.name,flush=True)
    subprocess.run([str(folder/"sweep"),"0","243","100000",str(folder/"open.txt")],
                   check=True,timeout=258)
```

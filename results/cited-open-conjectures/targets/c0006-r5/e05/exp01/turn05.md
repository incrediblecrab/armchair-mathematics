```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,8>;
const int m=6,n=33,ell=14,slack=2;
const U ALL=(1ULL<<n)-1;
int typ[n],ord[n],used[n],word[n],mult[8],stepv[8],tailid;
U bm[n],bytype[8],neigh[8];
vector<unsigned char> live;
vector<int> g;
long long visits[34],cutpr[34],losspr[34],appr[34],leaf;
bool interrupted=false,hit=false;
string winner;
auto starttime=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-starttime).count();}
int pc(U x){return __builtin_popcountll(x);}
int bit(U u){return __builtin_ctzll(u);}
bool blue(int a,int b){int d=(a-b+8)%8;return d<3||d>5;}
int red(const A& x){
    int e=0;for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!blue(a,b))e+=x[a]*x[b];return e;
}
int c2(int x){return x<2?0:x*(x-1)/2;}
void lattice(){
    int S=1;for(int a=0;a<8;++a){stepv[a]=S;S*=mult[a]+1;}
    tailid=S-1;live.assign(S,0);g.assign(S,90);
    vector<int> f(S,90);vector<array<int8_t,8>> cost(S);
    for(int id=0;id<S;++id){
        A x,y,dl={},dr={};int p=0;
        for(int a=0;a<8;++a){x[a]=id/stepv[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
        if(x[6]>x[0])continue;
        if(max(0,red(x)-c2(min(n-2*m,p-m)))+
           max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
        int sz[256]={};bool ok=true;
        for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
        for(int u=1;u<256&&ok;++u)if(sz[u]>m){
            int s=0;for(int b=0;b<8;++b)s+=y[b]*max(0,sz[u&neigh[b]]-m);
            if(s>m*(sz[u]-m))ok=false;
        }
        if(!ok)continue;
        live[id]=1;
        for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(blue(a,b)){
            dl[a]+=x[b];dr[a]+=y[b];
        }
        for(int a=0;a<8;++a)if(y[a]){
            int rl=0,cl=0,rc=min({m,p,n-1-p}),cc=min({m,p,n-p});
            for(int s=1;s<=m;++s){
                int ra=0,ca=0;
                for(int b=0;b<8;++b)if(blue(a,b)){
                    if(dl[b]>=s)ra+=y[b]-(b==a);
                    if(dr[b]-1>=s-1)ca+=x[b];
                }
                rl=max(rl,rc-s+1-ra);cl=max(cl,cc-s+1-ca);
            }
            cost[id][a]=rl+cl;
        }else cost[id][a]=-1;
    }
    f[0]=g[S-1]=0;
    for(int i=0;i<S;++i)if(live[i]&&f[i]<=slack)
        for(int a=0;a<8;++a)if(cost[i][a]>=0){
            int j=i+stepv[a];
            if(live[j])f[j]=min(f[j],f[i]+cost[i][a]);
        }
    for(int i=S-2;i>=0;--i)if(live[i])
        for(int a=0;a<8;++a)if(cost[i][a]>=0)g[i]=min(g[i],int(cost[i][a])+g[i+stepv[a]]);
    for(int i=0;i<S;++i)live[i]=(live[i]&&f[i]+g[i]<=slack);
    cout<<"count corridor "<<count(live.begin(),live.end(),1)<<endl;
}

// Replace the unknown interval by one of its blue cliques. Keep an edge
// from that interval to a fixed vertex only if all its possible ends are blue.
int forced(int l,int r,U middle){
    int w[n];bool compat[9][9]={};
    for(int a=0;a<8;++a)for(int b=0;b<8;++b)compat[a][b]=blue(a,b);
    compat[8][8]=1;
    for(int t=0;t<8;++t){
        U Q=bytype[t]|bytype[(t+1)%8]|bytype[(t+2)%8];
        U inside=middle&Q;
        if(!inside)continue;
        for(int a=0;a<8;++a)compat[a][8]=compat[8][a]=!(inside&~bm[bit(bytype[a])]);
        int k=0;
        for(int i=0;i<l;++i)w[k++]=typ[ord[i]];
        for(int i=pc(inside);i;--i)w[k++]=8;
        for(int i=r;i<n;++i)w[k++]=typ[ord[i]];
        int col[n]={};
        for(int i=k-2;i>=0;--i){
            int row=1;
            for(int j=i+1;j<k;++j)if(compat[w[i]][w[j]]){
                int L=1+max(1,col[j]),R=1+row;
                if(L>=ell)return 1;
                row=max(row,L);col[j]=max(col[j],R);
            }
        }
    }
    return 0;
}

// Upper-bound the exact number of occupied peeling slots for this partial
// order. Same-letter copies stay ordered, other middle copies are incomparable.
// In each column (row), only an edge whose lower (higher) endpoint is
// the UNIQUE possible minimum (maximum) can be removed unconditionally.
bool wasted(int l,int r,U middle){
    U before[n],after[n],pref=0,cols[n],rows[n];
    int low[n],high[n];
    for(int i=0;i<l;++i){
        int v=ord[i];before[v]=pref;pref|=1ULL<<v;after[v]=ALL^pref;low[v]=high[v]=i;
    }
    U suffix=ALL^(pref|middle);
    for(U q=middle;q;q&=q-1){
        int v=bit(q);U me=1ULL<<v,own=bytype[typ[v]]&middle;
        U small=(me-1)&own,big=own&~(small|me);
        before[v]=(pref|middle)&~(big|me);after[v]=(suffix|middle)&~(small|me);
        low[v]=l+pc(small);high[v]=r-1-pc(big);
    }
    U left=pref|middle;
    for(int i=r;i<n;++i){
        int v=ord[i];before[v]=left;left|=1ULL<<v;after[v]=ALL^left;low[v]=high[v]=i;
    }
    for(int j=0;j<n;++j)cols[j]=bm[j]&before[j];
    int misses=0;
    for(int t=0;t<2*m;++t){
        U *in=(t%2)?rows:cols,*out=(t%2)?cols:rows;
        U *witness=(t%2)?after:before;
        fill(out,out+n,0);
        int lo=(t+1)/2,hi=n-1-t/2;
        if(t%2)--hi;else ++lo;
        int nonempty=0,mustmiss=0;
        for(int j=0;j<n;++j){
            U u=in[j];
            if(u&&high[j]>=lo&&low[j]<=hi)++nonempty;
            if(!u&&low[j]>=lo&&high[j]<=hi)++mustmiss;
            for(U q=u;q;q&=q-1){
                int v=bit(q);
                if(u&witness[v])out[v]|=1ULL<<j;
            }
        }
        misses+=max(mustmiss,hi-lo+1-nonempty);
        if(misses>slack)return true;
    }
    return false;
}
int branchid=0;
long long nodes=0;
void dfs(int l,int r,int leftid,int rightid,U middle){
    if(hit||interrupted)return;
    if((++nodes&1023)==0 && elapsed()>245){interrupted=true;return;}
    int d=n-r+l;++visits[d];
    if(forced(l,r,middle)){++appr[d];return;}
    if(wasted(l,r,middle)){++losspr[d];return;}
    if(!middle){
        ++leaf;
        int col[n]={},best=1;
        for(int i=n-2;i>=0;--i){int row=1;
            for(int j=i+1;j<n;++j)if(blue(typ[ord[i]],typ[ord[j]])){
                int L=1+max(1,col[j]),R=1+row;row=max(row,L);
                col[j]=max(col[j],R);best=max(best,L);
            }
        }
        if(best<ell){
            hit=true;for(int i:ord)winner+=char('0'+typ[i]);
            cout<<"HIT "<<winner<<" max "<<best<<endl;
        }
        return;
    }
    bool takeleft=l<=n-r;
    for(int a=0;a<8;++a){
        U options=middle&bytype[a];if(!options)continue;
        int v=takeleft?bit(options):63-__builtin_clzll(options);
        int x=leftid+(takeleft?stepv[a]:0),y=rightid-(takeleft?0:stepv[a]);
        if(!live[x]||!live[y]){++cutpr[d+1];continue;}
        ord[takeleft?l:r-1]=v;
        dfs(l+takeleft,r-!takeleft,x,y,middle^(1ULL<<v));
        if(hit||interrupted)return;
    }
}
int main(){
    int k=0;
    for(int a=0;a<8;++a){
        mult[a]=(a==0||a==3||a==6)?1:m;
        for(int i=0;i<mult[a];++i){typ[k]=a;bytype[a]|=1ULL<<k;++k;}
        for(int b=0;b<8;++b)if(blue(a,b))neigh[a]|=1ULL<<b;
    }
    for(int v=0;v<n;++v)for(int u=0;u<n;++u)if(blue(typ[v],typ[u]))bm[v]|=1ULL<<u;
    lattice();
    for(int a=0;a<8&&!hit&&!interrupted;++a)if(live[stepv[a]]){
        cout<<"starting first letter "<<a<<" nodes "<<nodes<<" time "<<elapsed()<<endl;
        int v=bit(bytype[a]);ord[0]=v;
        dfs(1,n,stepv[a],tailid,ALL^(1ULL<<v));
    }
    cout<<(hit?"HIT":(interrupted?"TIME LIMIT":"EXCLUDED"))<<" leaves "<<leaf<<" nodes "<<nodes<<endl;
    cout<<"depth: visited / forced AP / excess slot losses / corridor rejects\n";
    for(int i=1;i<=n;++i)if(visits[i]||cutpr[i])
        cout<<i<<": "<<visits[i]<<" "<<appr[i]<<" "<<losspr[i]<<" "<<cutpr[i]<<"\n";
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"partial")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```

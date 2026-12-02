```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Resolve the 37 open k=5 level-one signatures from turn 5. For each
# support triple it suffices to start at its largest open allowance.
data = """3 12 17 19
3 13 16 19
3 14 15 18
4 6 6 8
4 11 17 19
4 12 16 19
4 13 15 19
4 14 14 19
5 5 6 8
5 12 15 18
5 13 14 18
6 11 15 18
6 12 14 18
6 13 13 18
7 12 13 18
8 12 12 18
9 11 12 18
10 10 12 18
"""
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint64_t;
using T=array<U,3>;
constexpr U A=(1ULL<<36)-1,X=(1ULL<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U bit(int x){return 1ULL<<x;}
U rot(U x,int n){return ((x<<n)|(x>>(36-n)))&A;}
U neg(U x){U z=0;for(;x;x&=x-1)z|=bit((36-idx(x))%36);return z;}
int d[9]={1,2,3,4,6,9,12,18,36},I[3]={0,0,1},J[3]={1,2,2},N[3],B;
U cm[3][9][36],hm[9][36],maptab[3][5][128],C[37][37],H[3];
int need[3][9];
U tried=0,stable=0,nodes=0;
bool stopped=false;
chrono::steady_clock::time_point deadline;

U trim(U x,int n){U a=0;while(n--){a|=x&-x;x&=x-1;}return a;}
U permitted(U f,int t){
    U r=0;
    for(int u=0;u<9;u++){
        int q=d[u],n=need[t][u];if(n*q>pc(f))continue;
        if(q==1)return f;
        U z=0;
        for(int s=0;s<36/q;s++)if((f&hm[u][s])==hm[u][s])z|=hm[u][s];
        if(pc(z)>=n*q)r|=z;
    }
    return r;
}
bool actual(T D,const U adj[3][3][36]){
    ++nodes;
    int a=-1,b=-1,best=0;
    for(int i=0;i<3;i++){
        if(pc(D[i])<N[i])return false;
        U dead=0;
        for(U x=D[i];x;x&=x-1){
            int s=idx(x),w=0;
            for(int j=0;j<3;j++)if(i!=j){
                int n=pc(D[j]&adj[i][j][s]);
                if(n<N[j]){dead|=bit(s);break;}
                w+=pc(D[j])-n;
            }
            if(w>best){best=w;a=i;b=s;}
        }
        if(dead){D[i]&=~dead;return actual(D,adj);}
    }
    if(!best){for(int i=0;i<3;i++)H[i]=trim(D[i],N[i]);return true;}
    T yes=D;for(int j=0;j<3;j++)if(j!=a)yes[j]&=adj[a][j][b];
    if(actual(yes,adj))return true;
    if(pc(D[a])==N[a])return false;
    D[a]&=~bit(b);return actual(D,adj);
}
bool masktest(U m){
    ++tried;
    if((tried&4095)==0 && chrono::steady_clock::now()>deadline){stopped=true;return false;}
    T f={bit(18),bit(18),bit(18)};
    for(int t=0;t<3;t++)for(int s=0;s<5;s++)f[t]|=maptab[t][s][(m>>(7*s))&127];
    for(;;){
        T old=f;
        for(int t=0;t<3;t++)if(!(f[t]=permitted(f[t],t)))return false;
        U inv=neg(f[2]);
        for(int t=0;t<3;t++){
            U z=0;
            for(U x=f[t];x;x&=x-1){
                int e=idx(x);
                U w=t==0?(f[1]&rot(f[2],e)):t==1?(f[0]&rot(inv,e)):(f[1]&rot(f[0],e));
                if(pc(w)>=N[3-I[t]-J[t]])z|=bit(e);
            }
            if(!(f[t]=z))return false;
        }
        if(old==f)break;
    }
    ++stable;
    U adj[3][3][36]{};
    for(int t=0;t<3;t++){
        U z=neg(f[t]);
        for(int s=0;s<36;s++){adj[I[t]][J[t]][s]=rot(f[t],s);adj[J[t]][I[t]][s]=rot(z,s);}
    }
    // Normalize one actual exponent on ray 0 to zero by common scaling.
    for(U x=f[0];x;x&=x-1){
        int e=idx(x);U cs=f[1]&adj[1][2][e];
        for(U y=cs;y;y&=y-1){
            int v=idx(y);
            if(actual({adj[1][0][e]&adj[2][0][v],f[0]&adj[2][1][v],cs},adj))return true;
        }
    }
    return false;
}
bool extras(U base,U free,int n){
    if(stopped)return false;
    if(!n)return masktest(base);
    if(pc(free)<n)return false;
    if(pc(free)==n)return masktest(base|free);
    while(pc(free)>=n){
        U b=free&-free;free^=b;
        if(extras(base|b,free,n-1))return true;
        if(stopped)break;
    }
    return false;
}
bool seeds(int t,int u,int j,int n,U m){
    if(stopped)return false;
    if(!n)return pc(m)<=B && extras(m,X^m,B-pc(m));
    for(int s=j;s+n<=36/d[u];s++)if(seeds(t,u,s+1,n-1,m|cm[t][u][s]))return true;
    return false;
}
int main(){
    C[0][0]=1;for(int n=1;n<=36;n++)for(int r=0;r<=n;r++)
        C[n][r]=C[n-1][r]+(r?C[n-1][r-1]:0);
    int power[36],inverse[37],V[3][2]={{1,0},{0,1},{-1,-1}},ext[38];
    power[0]=1;for(int i=1;i<36;i++)power[i]=2*power[i-1]%37;
    for(int i=1;i<37;i++)for(int j=1;j<37;j++)if(i*j%37==1)inverse[i]=j;
    int z=0;
    for(int s=0;s<38;s++)ext[s]=(s==0||s==1||s==37)?-1:z++;
    for(int t=0;t<3;t++)for(int e=0;e<36;e++){
        int i=I[t],j=J[t],x=(power[e]*V[j][0]-V[i][0]+74)%37,y=(power[e]*V[j][1]-V[i][1]+74)%37;
        int v=ext[x?y*inverse[x]%37:37];
        if((v<0)!=(e==18))return 2;
        for(int u=0;u<9;u++){
            int s=e%(36/d[u]);hm[u][s]|=bit(e);
            if(v>=0)cm[t][u][s]|=bit(v);
        }
        if(v>=0)for(int mask=0;mask<128;mask++)if(mask&(1<<(v%7)))maptab[t][v/7][mask]|=bit(e);
    }
    while(cin>>N[0]>>N[1]>>N[2]>>B){
        int seed=0;U best=~U(0);tried=stable=nodes=0;stopped=false;
        for(int t=0;t<3;t++){
            U work=0;
            for(int u=0;u<9;u++){
                int q=d[u],n=(N[I[t]]+q-1)/q+(N[J[t]]+q-1)/q-1;
                need[t][u]=n;
                if(q*n>B+1)continue;
                int g=36/q;
                U inside=C[g-1][n-1],outside=C[g-1][n];
                if(q*n-1<=B)work+=inside*C[36-q*n][B+1-q*n];
                if(q*n<=B)work+=outside*C[35-q*n][B-q*n];
            }
            if(work<best){best=work;seed=t;}
        }
        bool yes=false;
        deadline=chrono::steady_clock::now()+chrono::seconds(11);
        for(int u=0;u<9&&!yes&&!stopped;u++)if(need[seed][u]*d[u]<=B+1)
            yes=seeds(seed,u,0,need[seed][u],0);
        cout<<N[0]<<","<<N[1]<<","<<N[2]<<" B="<<B<<" "<<(yes?"YES":stopped?"OPEN":"NO")
            <<" enumerated_masks="<<tried<<"/"<<best<<" fixed_points="<<stable<<" packing_nodes="<<nodes;
        if(yes){
            U m=0;
            for(int i=0;i<3;i++){cout<<" H"<<i<<"=";for(U x=H[i];x;x&=x-1)cout<<idx(x)<<",";}
            for(int t=0;t<3;t++)for(U x=H[I[t]];x;x&=x-1)for(U y=H[J[t]];y;y&=y-1)
                m|=cm[t][0][(36+idx(y)-idx(x))%36];
            cout<<" exact_external="<<pc(m);if(pc(m)>B)return 3;
        }
        cout<<endl;
    }
}
'''
with TemporaryDirectory() as tmp:
    src=Path(tmp)/"m.cpp"; exe=Path(tmp)/"m"
    src.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=data,text=True,check=True)
```

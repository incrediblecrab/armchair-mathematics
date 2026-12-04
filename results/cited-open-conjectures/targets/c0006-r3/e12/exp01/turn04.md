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
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using Cl=array<U,2>;  // positive and negative membership literals
const int M=36;
int t,n,q,m,cnt[5],w[M],x[M],y[M],l[M][M],r[M][M];
int lc[M][5],rc[M][5],sz[5];
const int P[5][2]={{0,1},{0,2},{1,4},{2,3},{3,4}};
const int refl[5]={4,1,3,2,0};
bool blue[5][5],inK[5][5];
unsigned long long nodes,leaves,cores,gaps,models,cuts;
chrono::steady_clock::time_point deadline;
struct Limit {};
U bit(int i){return U(1)<<i;}
int zig(int h,int k){return h%2==0?h/2:k-1-h/2;}

int dp(int N,const bool a[M][M],int L[M][M],int R[M][M]){
    int ans=0;
    for(int i=N-1;i>=0;i--){
        R[i][i]=L[i][i]=1;
        for(int j=i+1;j<N;j++){
            int u=L[i][j-1],v=R[i+1][j];
            L[i][j]=a[i][j]?max(u,v+1):u;
            R[i][j]=a[i][j]?max(v,u+1):v;
        }
        ans=max(ans,L[i][N-1]);
    }
    return ans;
}

bool sat(const vector<Cl>& f,U yes,U no,U& model){
    while(true){
        int best=99;
        U branch=0;
        bool unit=false;
        for(auto c:f){
            if((c[0]&yes)||(c[1]&no))continue;
            U a=(c[0]|c[1])&~(yes|no);
            if(!a)return false;
            if(!(a&(a-1))){
                if(c[0]&a)yes|=a;else no|=a;
                unit=true;
            }else{
                int k=__builtin_popcount(a);
                if(k<best){best=k;branch=a&(-a);}
            }
        }
        if(unit)continue;
        if(!branch){model=yes;return true;}
        return sat(f,yes,no|branch,model)||sat(f,yes|branch,no,model);
    }
}

void repair(){
    bool base[M][M]={},A[M][M]={};
    int L[M][M],R[M][M];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        base[i][j]=blue[w[i]][w[j]];
    if(dp(n,base,L,R)>q)return;
    ++cores;
    vector<Cl> common;
    vector<vector<int>> tight;
    for(int k=0;k<5;k++)if(sz[k]==q){
        vector<int>K;
        for(int i=0;i<n;i++)if(inK[k][w[i]])K.push_back(i);
        tight.push_back(K);
        for(int v=0;v<n;v++)if(!inK[k][w[v]]){
            auto V=K;V.insert(lower_bound(V.begin(),V.end(),v),v);
            U neg=0;
            for(int e=1;e<m;e++){
                int a=V[zig(e-1,m)],b=V[zig(e,m)];
                if(!base[a][b])neg|=bit(a)|bit(b);
            }
            if(!neg)abort();
            common.push_back({0,neg});
        }
    }
    for(int g=0;g<=n;g++){
        vector<Cl> f=common;
        for(auto K:tight){
            int h=lower_bound(K.begin(),K.end(),g)-K.begin();
            K.insert(K.begin()+h,-1);
            U pos=0;
            for(int e=1;e<m;e++){
                int a=K[zig(e-1,m)],b=K[zig(e,m)];
                if(a==-1)pos|=bit(b);
                if(b==-1)pos|=bit(a);
            }
            f.push_back({pos,0});
        }
        U S;
        while(sat(f,0,0,S)){
            ++models;
            auto id=[g](int i){return i<g?i:i-1;};
            int N=n+1;
            for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
                if(i==g||j==g)A[i][j]=!(S&bit(id(i==g?j:i)));
                else{
                    int a=id(i),b=id(j);
                    A[i][j]=base[a][b]||((S&bit(a))&&(S&bit(b)));
                }
                A[j][i]=A[i][j];
            }
            int top=dp(N,A,L,R);
            if(top<=q){
                int tri=0;
                for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
                    for(int k=j+1;k<N;k++)tri+=!A[i][j]&&!A[i][k]&&!A[j][k];
                if(tri||top!=q)abort();
                printf("HIT t=%d gap=%d old_word=",t,g);
                for(int i=0;i<n;i++)putchar('A'+w[i]);
                printf(" S_1based=");
                for(int i=0;i<n;i++)if(S&bit(i))printf("%d,",i+1);
                printf(" maxAP=%d redTriangles=%d\n",top,tri);exit(0);
            }
            for(int st=0;st<N;st++)if(L[st][N-1]>=m){
                int i=st,j=N-1,rem=m;
                vector<int> p;
                bool left=true;
                while(rem>1){
                    if(left){
                        p.push_back(i);
                        while(j>i && !(A[i][j]&&R[i+1][j]>=rem-1))--j;
                        if(i==j)abort();
                        ++i;
                    }else{
                        p.push_back(j);
                        while(i<j && !(A[i][j]&&L[i][j-1]>=rem-1))++i;
                        if(i==j)abort();
                        --j;
                    }
                    left=!left;--rem;
                }
                p.push_back(left?i:j);
                auto V=p;sort(V.begin(),V.end());
                U pos=0,neg=0;
                for(int e=0;e<m;e++){
                    if(V[zig(e,m)]!=p[e])abort();
                    if(!e)continue;
                    int u=p[e-1],v=p[e];
                    if(!A[u][v])abort();
                    if(u==g||v==g)pos|=bit(id(u==g?v:u));
                    else if(!base[id(u)][id(v)])neg|=bit(id(u))|bit(id(v));
                }
                if((pos&S)||(neg&~S))abort();
                f.push_back({pos,neg});++cuts;
                if(!pos)common.push_back({0,neg});
            }
        }
        ++gaps;
    }
}

// Fix the word from the two ends inward. l[i][j] ends at left x_i;
// r[i][j] ends at right y_j. Only cross-edges are used in these prefixes.
bool cell(int i,int j){
    int a=l[i][j-1],b=r[i-1][j];
    l[i][j]=a;r[i][j]=b;
    if(blue[x[i]][y[j]]){
        r[i][j]=max(b,1+a);
        if(b)l[i][j]=max(a,1+b);
    }
    for(int k=0;k<5;k++){
        int budget=q-sz[k]+lc[i][k]+rc[j][k];
        // Append all K vertices not in the two consumed prefixes.
        if(inK[k][x[i]]&&l[i][j]>budget)return false;
        if(inK[k][y[j]]&&r[i][j]>budget)return false;
    }
    return true;
}
void dfs(int d,int e,bool canonical){
    ++nodes;
    if((nodes&32767)==0&&chrono::steady_clock::now()>=deadline)throw Limit();
    if(d+e==n){++leaves;repair();return;}
    bool left=d==e;
    for(int a=0;a<5;a++)if(cnt[a]){
        // Quotient by A<->E, C<->D. No full word is fixed.
        if(canonical&&a>refl[a])continue;
        bool ok=true;
        if(left){
            w[d]=x[d+1]=a;
            l[d+1][0]=1;
            for(int k=0;k<5;k++)lc[d+1][k]=lc[d][k]+inK[k][a];
            for(int j=1;j<=e&&ok;j++)ok=cell(d+1,j);
        }else{
            w[n-1-e]=y[e+1]=a;
            r[0][e+1]=0;
            for(int k=0;k<5;k++)rc[e+1][k]=rc[e][k]+inK[k][a];
            for(int i=1;i<=d&&ok;i++)ok=cell(i,e+1);
        }
        if(ok){
            --cnt[a];dfs(d+left,e+!left,canonical&&a==refl[a]);++cnt[a];
        }
    }
}
int main(){
    deadline=chrono::steady_clock::now()+chrono::seconds(249);
    for(int a=0;a<5;a++)blue[a][a]=true;
    for(int k=0;k<5;k++){
        int a=P[k][0],b=P[k][1];blue[a][b]=blue[b][a]=true;
        inK[k][a]=inK[k][b]=true;
    }
    for(t=2;t<=6;t++){
        n=5*t+2;q=2*t+1;m=q+1;
        for(int a=0;a<5;a++)cnt[a]=t+(a==0||a==4);
        for(int k=0;k<5;k++)sz[k]=cnt[P[k][0]]+cnt[P[k][1]];
        nodes=leaves=cores=gaps=models=cuts=0;
        bool complete=true;
        try{dfs(0,0,true);}catch(Limit&){complete=false;}
        printf("t=%d complete=%d nodes=%llu terminal=%llu avoiding_core_orbits=%llu "
               "UNSAT_gaps_mod_reflection_of_letters=%llu models=%llu cuts=%llu\n",
               t,int(complete),nodes,leaves,cores,gaps,models,cuts);
        fflush(stdout);
        if(!complete)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td) / "allorders"
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    "-x", "c++", "-", "-o", str(exe)], input=src, text=True, check=True)
    subprocess.run([str(exe)], timeout=272, check=True)
```

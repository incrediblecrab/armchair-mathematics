```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

W = "0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000"
w = dict(zip(combinations(range(26),2), W, strict=True))
labels = list(range(26))
labels.insert(6,6)
hint = "".join("0" if labels[i]==labels[j] else w[labels[i],labels[j]]
               for i,j in combinations(range(27),2))

# Search the unrestricted edge cube using exact flip costs. For blue,
# left[q] and right[q] count the two wings on either side of traversal
# edge q. Multiplying them counts copies through that edge even if its
# colour is presently wrong. The central b<f,c<f split also gives the
# total independently of these six derivatives.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
constexpr int N=27, M=351;
using Bits=array<int,M>;
Bits x,best,seed,tabu,dr,db,penalty;
int id[N][N],lo[M],hi[M],P[2*N][2*N],Q[2*N][2*N];
int L[6][M],S[6][M],nr,nb;
unsigned arc[N][N],adj[N];
mt19937 rng(471307);
int rnd(int n){return int(rng()%unsigned(n));}
int blue(int i,int j){return 1-x[id[i][j]];}
void evaluate(){
    fill(adj,adj+N,0u);
    for(int u=0;u<M;u++) if(x[u]){
        adj[lo[u]] |= 1u<<hi[u]; adj[hi[u]] |= 1u<<lo[u];
    }
    for(int i=0;i<N;i++)for(int j=i+2;j<i+N;j++){
        int v=j%N;
        P[i][j]=__builtin_popcount(adj[i]&adj[v]&arc[i][v]);
        if(j<N) P[i+N][j+N]=P[i][j];
    }
    for(int i=0;i<N;i++)for(int j=i+1;j<i+N;j++){
        int z=0;
        for(int h=i+2;h<=j-2;h++) z+=P[i][h]*P[h][j];
        Q[i][j]=z;
    }
    nr=0;
    for(int u=0;u<M;u++){
        int i=lo[u],j=hi[u];
        nr+=x[u]*Q[i][j];
        dr[u]=Q[i][j]+Q[j][i+N];
        L[0][u]=S[5][u]=1;
    }
    for(int q=1;q<=5;q++){
        if(q%2){
            for(int j=1;j<N;j++){
                int z=0;
                for(int i=0;i<j;i++){
                    int u=id[i][j]; L[q][u]=z; z+=(1-x[u])*L[q-1][u];
                }
            }
        }else{
            for(int i=0;i<N-1;i++){
                int z=0;
                for(int j=N-1;j>i;j--){
                    int u=id[i][j]; L[q][u]=z; z+=(1-x[u])*L[q-1][u];
                }
            }
        }
    }
    for(int q=4;q>=0;q--){
        if(q%2==0){
            for(int j=1;j<N;j++){
                int z=0;
                for(int i=j-1;i>=0;i--){
                    int u=id[i][j]; S[q][u]=z; z+=(1-x[u])*S[q+1][u];
                }
            }
        }else{
            for(int i=0;i<N-1;i++){
                int z=0;
                for(int j=i+1;j<N;j++){
                    int u=id[i][j]; S[q][u]=z; z+=(1-x[u])*S[q+1][u];
                }
            }
        }
    }
    nb=0;
    for(int f=1;f<N;f++){
        int outer=0;
        for(int c=0;c<f;c++){
            int u=id[c][f];
            nb+=outer*(1-x[u])*S[3][u];
            outer+=(1-x[u])*L[2][u];
        }
    }
    int redcheck=0,bluecheck=0;
    for(int u=0;u<M;u++){
        db[u]=0;
        for(int q=0;q<6;q++)db[u]+=L[q][u]*S[q][u];
        redcheck+=x[u]*dr[u]; bluecheck+=(1-x[u])*db[u];
    }
    if(redcheck!=5*nr || bluecheck!=6*nb)abort();
}
struct Cut{array<int,6> u; int size,col;};
vector<Cut> cuts;
void remember(){
    Cut k{}; int start=rnd(M);
    if(nr && (!nb || rnd(2)==0)){
        k.size=5;k.col=1;
        for(int z=0;z<M;z++){
            int u=(z+start)%M,a=lo[u],e=hi[u];
            if(!x[u]||!Q[a][e])continue;
            for(int c=a+2;c<=e-2;c++)if(P[a][c]&&P[c][e]){
                auto B=adj[a]&adj[c]&arc[a][c], D=adj[c]&adj[e]&arc[c][e];
                int b=__builtin_ctz(B),d=__builtin_ctz(D);
                k.u={u,id[a][b],id[b][c],id[c][d],id[d][e],0};
                goto done;
            }
        }
    }else if(nb){
        k.size=6;k.col=0;
        for(int z=0;z<M;z++){
            int u=(z+start)%M;
            if(x[u]||!S[0][u])continue;
            k.u[0]=u;
            for(int q=1;q<6;q++){
                int i=lo[u],j=hi[u],chosen=-1,seen=0;
                if(q%2){
                    for(int t=i+1;t<j;t++){
                        int v=id[t][j];
                        if(!x[v]&&S[q][v]&&rnd(++seen)==0)chosen=v;
                    }
                }else{
                    for(int t=i+1;t<j;t++){
                        int v=id[i][t];
                        if(!x[v]&&S[q][v]&&rnd(++seen)==0)chosen=v;
                    }
                }
                if(chosen<0)abort();
                u=k.u[q]=chosen;
            }
            goto done;
        }
    }
    abort();
    done:
    if(cuts.size()<96)cuts.push_back(k);else cuts[rnd(96)]=k;
}
void scorecuts(){
    penalty.fill(0);
    for(const Cut& c:cuts){
        int misses=0,last=-1;
        for(int j=0;j<c.size&&misses<2;j++) if(x[c.u[j]]!=c.col){misses++;last=c.u[j];}
        if(!misses)for(int j=0;j<c.size;j++)penalty[c.u[j]]--;
        if(misses==1)penalty[last]++;
    }
}
string bits(const Bits& a){string s;for(int y:a)s+=char('0'+y);return s;}
int main(int argc,char**argv){
    string input=argv[1]; if(input.size()!=M)return 2;
    for(int i=0,u=0;i<N;i++)for(int j=i+1;j<N;j++,u++){
        lo[u]=i;hi[u]=j;id[i][j]=id[j][i]=u;seed[u]=input[u]-'0';
    }
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)
        for(int h=(i+1)%N;h!=j;h=(h+1)%N)arc[i][j]|=1u<<h;
    x=best=seed;evaluate();
    if(nr!=0||nb!=4)abort();
    int opt=4,optR=nr,optB=nb,step=0,runs=0,ties=0;
    vector<Bits> pool{seed};
    long long visits[5]={};
    auto clock=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-clock).count();};
    while(elapsed()<246&&opt){
        runs++;
        x=pool[rnd(pool.size())];tabu.fill(-1);cuts.clear();
        int strength=(runs==1?0:1+rnd(2+(runs%19)));
        for(int j=0;j<strength;j++)x[rnd(M)]^=1;
        int local=1000000,last=step;
        int patience=600+rnd(3200),wr=2+rnd(4),wb=2+rnd(4);
        while(step-last<patience && opt){
            evaluate();
            int val=nr+nb;
            if(val<=4)visits[val]++;
            if(val<opt){
                opt=val;best=x;optR=nr;optB=nb;
                pool.clear();pool.push_back(x);ties=0;
                cout<<"new best "<<nr<<" "<<nb<<" at "<<step<<" bits "<<bits(x)<<endl;
            }else if(val==opt && (++ties%31)==0 && find(pool.begin(),pool.end(),x)==pool.end()){
                if(pool.size()<40)pool.push_back(x);else pool[rnd(40)]=x;
            }
            if(!opt)break;
            if(val<local){local=val;last=step;}
            if((step-last)%19==0)remember();
            if(step%127==0){wr=2+rnd(4);wb=2+rnd(4);}
            scorecuts();
            bool all=(rnd(8)==0),noise=(rnd(27)==0);
            int chosen=-1,minimum=1000000000,nt=0;
            for(int u=0;u<M;u++){
                if(!all && (x[u]?dr[u]:db[u])==0)continue;
                int rd=x[u]?-dr[u]:dr[u],bd=x[u]?db[u]:-db[u];
                if(tabu[u]>step && val+rd+bd>=opt)continue;
                int cost=noise?0:wr*rd+wb*bd+3*penalty[u];
                if(cost<minimum){chosen=u;minimum=cost;nt=1;}
                else if(cost==minimum&&rnd(++nt)==0)chosen=u;
            }
            if(chosen<0){tabu.fill(-1);continue;}
            x[chosen]^=1;tabu[chosen]=step+3+rnd(10);
            if((++step%2048)==0 && elapsed()>=246)break;
        }
    }
    cout<<"moves "<<step<<" restarts "<<runs<<" visits at 0..4";
    for(auto z:visits)cout<<" "<<z;
    cout<<"\nbest "<<optR<<" "<<optB<<" "<<bits(best)<<endl;
}
'''
with TemporaryDirectory(prefix="ap7-wing-walk-") as tmp:
    path = Path(tmp)/"walk.cpp"
    path.write_text(src)
    exe = str(path.with_suffix(""))
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path),"-o",exe],check=True)
    ans = subprocess.run([exe,hint],capture_output=True,text=True,timeout=265)
    print(ans.stdout,flush=True)
    if ans.returncode:
        raise RuntimeError((ans.returncode,ans.stderr))
r,b,bits = ans.stdout.splitlines()[-1].split()[1:]
red = dict(zip(combinations(range(27),2),map(int,bits),strict=True))
rc = sum(red[a,b] and red[b,c] and red[c,d] and red[d,e] and red[a,e]
         for a,b,c,d,e in combinations(range(27),5))
bc = sum(not(red[a,g] or red[b,g] or red[b,f] or red[c,f] or red[c,e] or red[d,e])
         for a,b,c,d,e,f,g in combinations(range(27),7))
assert (rc,bc)==(int(r),int(b))
print("Independent full enumeration:",rc,"/ 80730 red;",bc,"/ 888030 blue")
```

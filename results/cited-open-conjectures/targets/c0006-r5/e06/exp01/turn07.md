```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
const int N=33;
int red[8], W[8], remn[8], word[N], touch[8], rc[256], sz[256];
int rankCover[13], witness[14], cover[8192], need[14][16384];
struct Clique { int mask,n=0, redpos[8]{}, gaps[8]{}; };
vector<Clique> qs;
vector<int> cuts;
int R[N+1][N], hist[N+1];
long long nodes,pr[5];
Clock::time_point deadline;
bool interrupted,hit;

void init(){
    for(auto e:vector<pair<int,int>>{{0,1},{0,2},{0,6},{1,3},{1,4},{2,3},{2,7},{3,5},{4,5},{4,7},{5,6},{6,7}}){
        red[e.first]|=1<<e.second; red[e.second]|=1<<e.first;
    }
    // g = number of clique vertices later than x; rank q=0 is the last clique vertex.
    for(int g=0;g<=13;g++){
        int r=14-g;
        for(int v:{15-r,16-r}) if(v>=1&&v<=14&&v!=r){
            int q=12-(v-1-(v>r));
            witness[g]|=1<<q; rankCover[q]|=1<<g;
        }
    }
    for(int m=1;m<8192;m++) cover[m]=cover[m&(m-1)]|rankCover[__builtin_ctz(m)];
    // Minimum number of as-yet-unassigned red ranks needed to cover a set of gaps.
    for(int n=0;n<=13;n++) for(int m=1;m<16384;m++){
        int qbits=witness[__builtin_ctz(m)] & ~((1<<n)-1);
        int v=50;
        while(qbits){int q=__builtin_ctz(qbits);qbits&=qbits-1;
            v=min(v,1+need[n][m&~rankCover[q]]);
        }
        need[n][m]=v;
    }
}
void modify(int t,bool put){
    for(auto &c:qs){
        if(c.mask>>t&1){
            if(!put)--c.n;
            for(int u=0;u<8;u++) if(red[t]>>u&1)c.redpos[u]^=1<<c.n;
            if(put)++c.n;
        }
    }
}
bool cliqueOK(){
    for(const auto &c:qs) for(int t=0;t<8;t++) if(!(c.mask>>t&1)){
        int have=cover[c.redpos[t]], k=0;
        int rs=red[t]&c.mask;
        while(rs){int i=__builtin_ctz(rs);rs&=rs-1;k+=remn[i];}
        if(need[c.n][c.gaps[t]&~have]>k)return false;
        int possible=have|(k?cover[8191^((1<<c.n)-1)]:0);
        if(remn[t] && !(possible & (16383^((1<<c.n)-1))))return false;
    }
    return true;
}
bool extendibleAP(int d){
    // Attach arbitrary remaining prefix vertices, all blue to the selected
    // outer right vertices, to a witnessed odd right-starting suffix path.
    for(int mask:cuts){
        int left=0, lm=rc[mask];
        while(lm){int t=__builtin_ctz(lm);lm&=lm-1;left+=remn[t];}
        if(!left)continue;
        int later=0;
        for(int j=0;j<d;j++) if(mask>>word[j]&1){
            int odd=(R[d][j]-1)/2*2+1;
            if(odd+1+2*min(left-1,later)>=14)return true;
            later++;
        }
    }
    return false;
}
void certificate(){
    int A[N][N]{},B[N][N]{},tri=0;
    for(int i=0;i<N;i++){printf("%d",word[N-1-i]);for(int j=i+1;j<N;j++)
        if(!(red[word[N-1-i]]>>word[N-1-j]&1))A[i][j]=1;
    }
    puts("");
    long long D[N][N]{},T[N][N]{};
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        D[i][j]=A[i][j];
        for(int k=j+1;k<N;k++)tri+=!A[i][j]&&!A[i][k]&&!A[j][k];
    }
    for(int v=3;v<=14;v++){
        memset(T,0,sizeof(T));
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(A[i][j])
            for(int h=i+1;h<j;h++)T[i][j]+=(v%2?D[i][h]:D[h][j]);
        memcpy(D,T,sizeof(D));
    }
    long long sum=0;for(auto &row:D)for(auto x:row)sum+=x;
    printf("triangles=%d left_AP14=%lld\n",tri,sum);
    if(tri||sum)abort();
    for(int i=0;i<N;i++){printf("%d:",i+1);for(int j=i+1;j<N;j++)if(!A[i][j])printf(" %d",j+1);puts("");}
}
void dfs(int d,int slack){
    nodes++;hist[d]++;
    if(!(nodes%4096)&&Clock::now()>=deadline){interrupted=true;return;}
    if(d==N){hit=true;certificate();return;}
    for(int t=0;t<8;t++)if(remn[t]){
        word[d]=t;--remn[t];
        int row=1;
        R[d+1][d]=1;
        for(int j=d-1;j>=0;j--){
            int old=R[d][j];R[d+1][j]=old;
            if(!(red[t]>>word[j]&1)){
                R[d+1][j]=max(old,1+row);
                row=max(row,1+old);
            }
        }
        int miss=min(6,(d+1)/2)-min(6,row/2);
        if(row>=14)pr[0]++;
        else if(miss>slack)pr[1]++;
        else{
            unsigned changed=0;
            for(int a=0;a<(int)qs.size();a++){
                auto &c=qs[a];if(!(c.mask>>t&1)&&!(c.gaps[t]>>c.n&1)){
                    c.gaps[t]|=1<<c.n;changed|=1u<<a;
                }
            }
            modify(t,true);
            if(!cliqueOK())pr[2]++;
            else if(extendibleAP(d+1))pr[3]++;
            else dfs(d+1,slack-miss);
            modify(t,false);
            for(int a=0;a<(int)qs.size();a++)if(changed>>a&1)qs[a].gaps[t]^=1<<qs[a].n;
        }
        ++remn[t];if(interrupted||hit)return;
    }
}
int main(int argc,char **argv){
    init();
    for(int a=1;a<argc;a++){
        string w=argv[a];int edges=0;
        for(int t=0;t<8;t++)remn[t]=W[t]=w[t]-'0';
        for(int t=0;t<8;t++)for(int u=0;u<t;u++)if(red[t]>>u&1)edges+=W[t]*W[u];
        qs.clear();cuts.clear();
        for(int m=1;m<256;m++){
            int u=0,z=0;
            for(int t=0;t<8;t++)if(m>>t&1){u|=red[t];z+=W[t];}
            if(!(u&m)&&z==13){Clique c{};c.mask=m;qs.push_back(c);}
            rc[m]=255^u;
        }
        // Only inclusion-maximal right type sets for a given common blue neighbourhood.
        for(int m=1;m<256;m++)if(rc[m]&&rc[rc[m]]==m)cuts.push_back(m);
        nodes=0;memset(pr,0,sizeof(pr));memset(hist,0,sizeof(hist));interrupted=hit=false;
        auto start=Clock::now();deadline=start+chrono::seconds(46);
        dfs(0,edges-210);
        printf("%s %s nodes=%lld pruned(AP,row-miss,clique,extension)=%lld,%lld,%lld,%lld seconds=%.2f\n",
               w.c_str(),hit?"HIT":interrupted?"PARTIAL":"EXHAUSTED",nodes,pr[0],pr[1],pr[2],pr[3],
               chrono::duration<double>(Clock::now()-start).count());
        printf("depths:");for(int i=0;i<=N;i++)if(hist[i])printf(" %d:%d",i,hist[i]);puts("");fflush(stdout);
        if(hit)break;
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"order.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(path/"order.cpp"),"-o",str(path/"order")],check=True)
    subprocess.run([str(path/"order"),"12664536","12665526","11663646","11662656","11661666"],check=True)
```

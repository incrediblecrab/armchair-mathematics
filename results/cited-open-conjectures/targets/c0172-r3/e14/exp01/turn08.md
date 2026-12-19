```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <deque>
#include <map>
#include <vector>
using namespace std;
using B=__uint128_t;
using Row=array<B,4>;
using Mat=array<Row,400>;
using Key=array<Row,27>;
int ix[4][4][16][16],su[400],sr[400],sa[400],sb[400],g[5][400];
int permu[24][400],own[400],pii[400],rep[27],nr;
B one(int j){return B(1)<<(j%100);}
int pop(int x){return __builtin_popcount(x);}
int sat(int x){return pop(x)>=3?15:x;}
int take(B &m){
    unsigned long long lo=m;
    int j=lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(m>>64));
    m&=m-1;return j;
}
Mat down;
void init(){
    int n=0;
    for(int u=0;u<4;u++)for(int r=0;r<4;r++)
    for(int a=0;a<16;a++)if((a>>r&1)&&sat(a)==a)
    for(int b=0;b<16;b++)if((b>>u&1)&&sat(b)==b){
        ix[u][r][a][b]=n;su[n]=u;sr[n]=r;sa[n]=a;sb[n++]=b;
    }
    for(int i=0;i<n;i++){
        for(int h=0;h<5;h++)g[h][i]=ix[su[i]][sr[i]][sat(sa[i]|(h==4?0:1<<h))][sb[i]];
        for(int j=0;j<n;j++)if(su[i]==su[j]&&sr[i]==sr[j]&&
          !(sa[j]&~sa[i])&&!(sb[j]&~sb[i]))down[i][su[j]]|=one(j);
    }
    array<int,4> p={0,1,2,3};int z=0;
    do{
        int m[16]={};
        for(int a=0;a<16;a++)for(int j=0;j<4;j++)if(a>>j&1)m[a]|=1<<p[j];
        for(int i=0;i<n;i++)permu[z][i]=ix[p[su[i]]][p[sr[i]]][m[sa[i]]][m[sb[i]]];
        z++;
    }while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<n;i++){
        bool first=true;
        for(auto &p:permu)if(p[i]<i)first=false;
        if(first){
            rep[nr]=i;
            for(int t=0;t<24;t++){int j=permu[t][i];own[j]=nr;pii[j]=t;}
            nr++;
        }
    }
    if(n!=400||nr!=27)__builtin_trap();
}
Mat expand(const Key& k){
    Mat m={};
    for(int i=0;i<400;i++)for(int u=0;u<4;u++){
        B b=k[own[i]][u];
        while(b){int j=permu[pii[i]][100*u+take(b)];m[i][su[j]]|=one(j);}
    }
    return m;
}
Key key(const Mat&m){Key k;for(int z=0;z<nr;z++)k[z]=m[rep[z]];return k;}
Mat pre(bool core,const Mat&t){
    Mat m={};
    for(int i=0;i<400;i++)for(int v=0;v<4;v++){
        int u=su[i],r=sr[i],a=sa[i],b=sb[i],j;
        if(core){
            if(sat(a|1<<v)!=15)continue;
            j=ix[v][r][1<<u|1<<r][sat(b|1<<v)];
        }else{
            if(sat(b|1<<v)!=15)continue;
            j=ix[u][v][sat(a|1<<v)][1<<u|1<<r];
        }
        for(int l=0;l<4;l++)m[i][l]|=t[j][l];
    }
    return m;
}
struct Rel{Key k;Mat m;int progress;bool live=true;};
deque<Rel>L;vector<int> groups[5];deque<int> work;
bool sub(const Key&a,const Key&b){
    for(int i=0;i<27;i++)for(int u=0;u<4;u++)if(a[i][u]&~b[i][u])return false;
    return true;
}
bool covered(int k,const Key&t){
    for(int id:groups[k])if(sub(L[id].k,t))return true;
    return false;
}
bool add(int k,const Key&t){
    if(covered(k,t))return false;
    auto&v=groups[k];
    v.erase(remove_if(v.begin(),v.end(),[&](int i){
        if(!sub(t,L[i].k))return false;
        L[i].live=false;return true;
    }),v.end());
    int id=L.size();L.push_back({t,expand(t),k,true});v.push_back(id);work.push_back(id);return true;
}
// Post-credit only real neighbors, then permit forgetting earned colors.
B post(B b,int v,int h,int u){
    B z=0;while(b){int j=100*v+take(b);z|=down[g[h][g[u][j]]][v];}return z;
}
Key join(const Mat&T,const Mat&U,int mode){
    Key k={};
    for(int e=0;e<27;e++){
        int i=rep[e],u=su[i];
        for(int v=0;v<4;v++){
            if(mode==1&&v==u)continue;
            for(int h=(mode==0?4:0);h<=(mode==0?4:3);h++){
                // mode 0: ordinary triangle, mode 1: triangle with center h.
                int s=g[v][g[h][i]];
                B out=0;
                for(int p=0;p<4;p++){
                    if(mode==1&&(p==u||p==v))continue;
                    B b=T[s][p];
                    while(b){int j=100*p+take(b);out|=U[g[h][j]][v];}
                }
                k[e][v]|=post(out,v,h,u);
            }
        }
    }
    return k;
}
Key local(const Mat&T,const Mat&U){
    // Consecutive real sides a--p--b in different arcs. x touches a,p;
    // y touches p,b. Check x using a,p,y and y using p,b,x. No ab chord.
    Key k={};
    for(int e=0;e<27;e++){
        int i=rep[e],a=su[i];
        for(int x=0;x<4;x++)for(int p=0;p<4;p++)if(p!=a&&p!=x)
        for(int y=0;y<4;y++)if(y!=p&&y!=a){
            Row out={};B b=T[g[x][i]][p];
            while(b){
                int j=g[x][g[y][100*p+take(b)]];
                for(int v=0;v<4;v++)if(v!=p&&v!=x)out[v]|=U[j][v];
            }
            for(int v=0;v<4;v++)k[e][v]|=post(out[v],v,y,4);
        }
    }
    return k;
}
int main(){
    init();Mat t=pre(true,down);
    for(int i=0;i<=4;i++){add(i,key(t));Mat next=pre(false,t);if(i==4&&next!=t)__builtin_trap();t=next;}
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    long long ops=0;
    while(!work.empty()&&sec()<135&&L.size()<1600){
        int i=work.front();work.pop_front();if(!L[i].live)continue;
        for(int j=0;j<=i;j++)if(L[j].live){
            int k=min(4,L[i].progress+L[j].progress);
            for(int h=0;h<2;h++)for(int d=0;d<1+(i!=j);d++){
                add(k,join(L[d?j:i].m,L[d?i:j].m,h));ops++;
            }
        }
    }
    printf("ordinary + centered triangle antichain: saturated=%d allocated=%zu joins=%lld sizes",
      work.empty(),L.size(),ops);for(auto&v:groups)printf(" %zu",v.size());puts("");fflush(stdout);
    int hit=0,miss=0,first=0;
    for(int i=0;i<(int)L.size();i++)if(L[i].live)
    for(int j=0;j<(int)L.size();j++)if(L[j].live&&sec()<247){
        int k=min(4,L[i].progress+L[j].progress);
        Key z=local(L[i].m,L[j].m);
        if(covered(k,z))hit++;
        else{miss++;if(first++<10)printf("local miss ids/progress %d %d / %d %d\n",i,j,L[i].progress,L[j].progress);}
    }
    printf("two-child corner gadget, no chord and no credit from second common endpoint: inclusions %d misses %d\n",hit,miss);
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"j.cpp"
    p.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p),"-o",d+"/j"],check=True)
    subprocess.run([d+"/j"],check=True,timeout=275)
```

```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using P=array<int,2>; using T=array<int,3>; using R=array<int,4>;
using Bits=unsigned __int128;
using Row=array<int,21>;
const P dir[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
P plusp(P a,P b,int k=1){return {a[0]+k*b[0],a[1]+k*b[1]};}
int id[9][9],inner[45],nv,ni,incident[45][6],rev7[128],equalpairs[128];
P xy[45];
vector<R> rh;
vector<Row> rows;
vector<pair<Bits,Bits>> balance;
Bits pairmask[3][7],initmask[3][128];
int at(P p){return p[0]<0 || p[1]<0 || p[0]+p[1]>8 ? -1:id[p[0]][p[1]];}
Bits bit(int i){return Bits(1)<<i;}
int pop(Bits x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int take(Bits &x){
    auto l=(unsigned long long)x;
    int i=l?__builtin_ctzll(l):64+__builtin_ctzll((unsigned long long)(x>>64));
    x&=x-1;return i;
}
void setup(){
    for(int i=0;i<9;i++)for(int j=0;i+j<=8;j++){
        id[i][j]=nv;xy[nv]={i,j};inner[nv++]=(i && j && i+j<8)?ni++:-1;
    }
    for(auto &v:incident)fill(v,v+6,-1);
    for(int t=0;t<3;t++)for(int k=0;k<45;k++){
        P x=xy[k],a=plusp(x,dir[t]),b=plusp(x,dir[t+1]),c=plusp(a,dir[t+1]);
        if(at(a)<0 || at(b)<0 || at(c)<0)continue;
        R q={at(a),at(b),k,at(c)};
        int ri=rh.size();
        for(int e=0;e<6;e++)if(plusp(a,dir[e])==b){
            incident[q[0]][e]=incident[q[1]][(e+3)%6]=ri;
        }
        Row z{};
        for(int e=0;e<4;e++)if(inner[q[e]]>=0)z[inner[q[e]]]+=(e<2?1:-1);
        rows.push_back(z);rh.push_back(q);
    }
    if(nv!=45 || ni!=21 || rh.size()!=84)abort();
    for(int i=0;i<45;i++)if(inner[i]>=0){
        for(int j=0;j<3;j++){
            Bits L=bit(incident[i][j])|bit(incident[i][j+1]);
            Bits R=bit(incident[i][j+3])|bit(incident[i][(j+4)%6]);
            array<int,45> z{};
            for(int k=0;k<84;k++)if((L|R)&bit(k))for(int h=0;h<4;h++)
                z[rh[k][h]]+=(L&bit(k)?1:-1)*(h<2?1:-1);
            if(any_of(z.begin(),z.end(),[](int a){return a!=0;}))abort();
            balance.push_back({L,R});
        }
    }
    P corner[3]={{0,0},{8,0},{0,8}}, side[3]={{1,0},{-1,1},{0,-1}};
    for(int t=0;t<3;t++)for(int j=1;j<=7;j++){
        int i=at(plusp(corner[t],side[t],j));Bits m=0;
        for(int r:incident[i])if(r>=0)m|=bit(r);
        if(pop(m)!=2)abort();
        array<int,45> z{};
        for(int k=0;k<84;k++)if(m&bit(k))for(int h=0;h<4;h++)z[rh[k][h]]+=h<2?1:-1;
        z[i]-=2; z[at(plusp(xy[i],side[t]))]++; z[at(plusp(xy[i],side[t],-1))]++;
        if(any_of(z.begin(),z.end(),[](int a){return a!=0;}))abort();
        pairmask[t][j-1]=m;
        for(int w=0;w<128;w++)if(!(w>>(j-1)&1))initmask[t][w]|=m;
    }
    for(int w=0;w<128;w++){
        int k=0;
        for(int j=0;j<7;j++)rev7[w]|=((w>>j)&1)<<(6-j);
        for(int j=1;j<=8;j++)if(j==8 || (w>>(j-1)&1)){
            equalpairs[w]+=(j-k)*(j-k-1)/2;k=j;
        }
    }
}
Bits closure(Bits m){
    Bits old;
    do{
        old=m;
        for(auto p:balance){
            if((m&p.first)==p.first)m|=p.second;
            if((m&p.second)==p.second)m|=p.first;
        }
    }while(old!=m);
    return m;
}
int orbit(T w){
    T a[6];for(int j=0;j<3;j++){
        a[j]={w[j],w[(j+1)%3],w[(j+2)%3]};
        a[j+3]={rev7[w[j]],rev7[w[(j+2)%3]],rev7[w[(j+1)%3]]};
    }
    sort(a,a+6);
    return a[0]==w ? int(unique(a,a+6)-a):0;
}
// Exact row echelon form using primitive integer rows, with arithmetic guards.
struct System{
    Row mat[21]{};int rank=0;
    void insert(Row z){
        for(int i=0;i<21;i++)if(z[i]){
            Row &u=mat[i];
            if(!u[i]){
                if(z[i]<0)for(int &x:z)x=-x;
                u=z;rank++;return;
            }
            int a=u[i],b=z[i],d=gcd(a,b);a/=d;b/=d;int g=0;z[i]=0;
            for(int j=i+1;j<21;j++){
                long long v=(long long)a*z[j]-(long long)b*u[j];
                if(abs(v)>100000000)abort();
                z[j]=int(v);g=gcd(g,z[j]);
            }
            if(!g)return;
            if(g>1)for(int j=i+1;j<21;j++)z[j]/=g;
        }
    }
    bool lift(int x,int y,Row &z) const {
        int f=0;int q[2]={x,y};
        for(int i=0;i<21;i++)if(!mat[i][i])z[i]=q[f++];
        if(f!=2)abort();
        for(int i=20;i>=0;i--)if(mat[i][i]){
            long long s=0;for(int j=i+1;j<21;j++)s-=(long long)mat[i][j]*z[j];
            if(s%mat[i][i])return false;
            if(abs(s/mat[i][i])>1000000)abort();
            z[i]=s/mat[i][i];
        }
        return true;
    }
};
int main(){
    setup();
    map<int,long> hist,small,clash,moves,unresolved,proved;
    map<P,long> comparison;
    map<int,T> first;
    long total=0,impossible=0,unexamined=0;
    for(int a=0;a<128;a++)for(int b=a;b<128;b++)for(int c=a;c<128;c++){
        T w={a,b,c};int weight=orbit(w);if(!weight)continue;total+=weight;
        int stat=21-equalpairs[a]-equalpairs[b]-equalpairs[c];
        Bits m=closure(initmask[0][a]|initmask[1][b]|initmask[2][c]);
        bool ok=true;
        for(int t=0;t<3 && ok;t++)for(int j=0;j<7;j++)
            if((w[t]>>j&1) && (m&pairmask[t][j])==pairmask[t][j]){ok=false;break;}
        if(!ok){impossible+=weight;clash[stat]+=weight;continue;}
        // Fewer than 19 equalities cannot give a two-dimensional kernel.
        // Compute all small-statistic cases anyway to diagnose other forced constraints.
        if(pop(m)<19 && stat>2){unexamined+=weight;continue;}
        System S; Bits left=m;
        while(left)S.insert(rows[take(left)]);
        int d=21-S.rank;
        hist[d]+=weight;
        if(stat>=0 && stat<=3)comparison[{stat,d}]+=weight;
        if(d!=2)continue;
        small[stat]+=weight;
        int n=0;
        for(int x=-4;x<=4;x++)for(int y=-4;y<=4;y++){
            if(!x && !y)continue;
            Row z{};
            if(!S.lift(x,y,z))continue;
            bool feasible=true;
            for(int j=0;j<84;j++){
                R r=rh[j];int slack=0;
                for(int k=0;k<4;k++)if(inner[r[k]]>=0)slack+=(k<2?1:-1)*z[inner[r[k]]];
                if((m&bit(j)) && slack)abort();
                if(slack < -1){feasible=false;break;}
            }
            n+=feasible;
        }
        moves[n]+=weight;
        if(n<3){unresolved[stat]+=weight;first.emplace(stat,w);}
        else proved[stat]+=weight;
    }
    if(total!=128L*128*128)abort();
    printf("ordered patterns %ld; impossible by propagated positive-gap clash %ld; omitted with <19 forced rows and statistic>2: %ld\n",total,impossible,unexamined);
    printf("exact propagated kernel dimension:");for(auto kv:hist)printf(" %d:%ld",kv.first,kv.second);puts("");
    printf("small statistic --> kernel:");for(auto kv:comparison)printf(" (%d,%d):%ld",kv.first[0],kv.first[1],kv.second);puts("");
    printf("plane patterns by statistic:");for(auto kv:small)printf(" %d:%ld",kv.first,kv.second);puts("");
    printf("guaranteed nonzero moves on planes:");for(auto kv:moves)printf(" %d:%ld",kv.first,kv.second);puts("");
    printf("plane patterns without three guaranteed moves:");for(auto kv:unresolved){
        T w=first.at(kv.first);printf(" %d:%ld:first=(%d,%d,%d)",kv.first,kv.second,w[0],w[1],w[2]);
    }puts("");
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"prop.cc"; p.write_text(src)
    exe=str(Path(d)/"prop")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```

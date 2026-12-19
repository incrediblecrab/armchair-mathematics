```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri=vector<array<int,3>>;
struct Rot{
    int r[14][14]{},d[14]{};
    Rot(const Tri& f){
        int s[14][14]{};
        for(auto t:f)for(int j=0;j<3;j++){
            int a=t[j],b=t[(j+1)%3];s[a][b]=t[(j+2)%3];r[a][0]=b;++d[a];
        }
        for(int a=0;a<14;a++)for(int j=1;j<d[a];j++)r[a][j]=s[a][r[a][j-1]];
    }
};
string canon(int n,const Rot& z){
    int md=*min_element(z.d,z.d+n),nd=14;
    for(int a=0;a<n;a++)if(z.d[a]==md)
        for(int j=0;j<md;j++)nd=min(nd,z.d[z.r[a][j]]);
    string best;
    for(int a=0;a<n;a++)if(z.d[a]==md)
        for(int j=0;j<md;j++)if(z.d[z.r[a][j]]==nd)for(int step:{-1,1}){
            int lab[14],q[14],start[14],end=1;
            fill(lab,lab+n,-1);lab[a]=0;q[0]=a;start[0]=j;
            string out;out.reserve(7*n);bool worse=false;
            for(int h=0;h<end&&!worse;h++){
                int v=q[h],p=start[h],d=z.d[v];out+=char(d);
                for(int l=0;l<d;l++,p=(p+step+d)%d){
                    int w=z.r[v][p];
                    if(lab[w]<0){
                        lab[w]=end;q[end]=w;int i=0;while(z.r[w][i]!=v)++i;
                        start[end++]=i;
                    }
                    out+=char(lab[w]);
                }
                worse=!best.empty()&&out.compare(0,out.size(),best,0,out.size())>0;
            }
            if(!worse&&(best.empty()||out<best))best=out;
        }
    return best;
}
using U=uint64_t;
using Dom=array<U,24>;
unsigned adj[24];
int mask8[56],idx[256],n,steps;
U allow8[56],full=(U(1)<<56)-1;
int pc(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
bool prop(Dom& d,unsigned todo){
    while(todo){
        int v=bit(todo);todo&=todo-1;
        U m=d[v],a=0;if(pc(m)>10)continue;
        while(m){a|=allow8[bit(m)];m&=m-1;}
        for(unsigned s=adj[v];s;s&=s-1){
            int w=bit(s);U f=d[w]&a;
            if(!f)return false;
            if(f!=d[w]){d[w]=f;todo|=1u<<w;}
        }
    }
    return true;
}
bool solve(Dom& d){
    if(++steps>500)return false;
    int v=-1,best=100000;
    for(int i=0;i<n;i++){
        int k=pc(d[i]);if(k<2)continue;
        int score=k*128;
        for(unsigned s=adj[i];s;s&=s-1){
            int p=pc(d[bit(s)]);if(p>1)score-=20-min(18,p);
        }
        if(score<best){best=score;v=i;}
    }
    if(v<0)return true;
    for(U c=d[v];c&&steps<=500;c&=c-1){
        Dom e=d;e[v]=c&-c;
        if(prop(e,1u<<v)&&solve(e)){d=e;return true;}
    }
    return false;
}
string g6(){
    string g(1,char(63+n));int b=0,k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        b=2*b+int((adj[i]>>j)&1);
        if(++k==6){g+=char(63+b);b=k=0;}
    }
    if(k)g+=char(63+(b<<(6-k)));return g;
}
int eg,pairs,c1,c2,pending,printed;
void test(const Tri& f){
    int first[14][14];for(auto& r:first)fill(r,r+14,-1);
    n=f.size();fill(adj,adj+n,0u);
    for(int h=0;h<n;h++)for(int j=0;j<3;j++){
        int a=f[h][j],b=f[h][(j+1)%3];if(a>b)swap(a,b);
        int k=first[a][b];
        if(k<0)first[a][b]=h;
        else{adj[h]|=1u<<k;adj[k]|=1u<<h;}
    }
    int tr=0;
    for(int i=0;i<n;i++){
        assert(pc(adj[i])==3);
        for(unsigned s=adj[i];s;s&=s-1)tr+=pc(adj[i]&adj[bit(s)]);
    }
    assert(tr%6==0);tr/=6;if(tr>2)return;
    bool had=false;
    for(int u=0;u<n;u++)for(unsigned s=adj[u];s;s&=s-1){
        int v=bit(s);
        if(v<=u||pc(adj[u]&adj[v])!=tr)continue;
        had=true;++pairs;
        adj[u]^=1u<<v;adj[v]^=1u<<u;
        bool ok=false;
        for(int shared:{1,2}){
            Dom d;d.fill(full);d[u]=U(1)<<idx[7];d[v]=U(1)<<idx[shared==1?25:11];
            steps=0;
            if(!prop(d,(1u<<u)|(1u<<v))||!solve(d))continue;
            int tickets[8]{};
            for(int a=0;a<n;a++){
                assert(pc(d[a])==1);
                int m=mask8[bit(d[a])];assert(pc(m)==3);
                for(unsigned z=adj[a];z;z&=z-1)assert(!(m&mask8[bit(d[bit(z)])]));
                for(int i=0;i<8;i++)if(m&(1<<i))tickets[i]|=1<<a;
            }
            int overlap=0;
            for(int t:tickets)overlap+=((t>>u)&1)&&((t>>v)&1);
            assert(overlap==shared);
            if(n==22&&!printed++){
                cout<<"Example patch (deleted already) "<<g6()<<" ports "<<u<<" "<<v
                    <<" tickets in hex";for(int t:tickets)cout<<" "<<hex<<t;cout<<dec<<endl;
            }
            (shared==1?c1:c2)++;ok=true;break;
        }
        adj[u]|=1u<<v;adj[v]|=1u<<u;
        if(!ok){if(++pending<=100)cout<<"PENDING core "<<g6()<<" ports "<<u<<" "<<v<<endl;}
    }
    eg+=had;
}
int main(){
    int k=0;
    for(int m=0;m<256;m++)if(pc(m)==3){idx[m]=k;mask8[k++]=m;}
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)
        if(!(mask8[i]&mask8[j]))allow8[i]|=U(1)<<j;
    vector<Tri> level{{{0,1,2},{0,3,1},{0,2,3},{1,3,2}}};
    int census[]={1,1,2,5,14,50,233,1249,7595,49566};
    for(int m=4;m<=13;m++){
        assert(int(level.size())==census[m-4]);
        eg=pairs=c1=c2=pending=0;for(auto& t:level)test(t);
        assert(c1+c2+pending==pairs);
        cout<<"n="<<2*m-4<<" polyhedral="<<level.size()<<" eligible="<<eg<<" edges="
            <<pairs<<" certified 1/8="<<c1<<" 1/4="<<c2<<" pending="<<pending<<endl;
        if(m==13)break;
        unordered_set<string> seen;vector<Tri> next;
        for(auto& t:level){
            Rot z(t);
            for(int v=0;v<m;v++)for(int j=0;j<z.d[v];j++)
                for(int k=1;k<=3&&2*k<=z.d[v];k++){
                    int a=z.r[v][j],b=z.r[v][(j+k)%z.d[v]];
                    bool good=true;
                    for(int x=0;x<m;x++)if(x!=v&&z.d[x]+(x==a||x==b)<k+2)good=false;
                    if(!good)continue;
                    bool moved[14]{};
                    for(int h=0;h<k;h++)moved[z.r[v][(j+h)%z.d[v]]]=true;
                    Tri u=t;
                    for(auto& f:u)for(int h=0;h<3;h++)
                        if(f[h]==v&&moved[f[(h+1)%3]]){f[h]=m;break;}
                    u.push_back({v,a,m});u.push_back({v,m,b});
                    if(seen.insert(canon(m+1,Rot(u))).second)next.push_back(move(u));
                }
        }
        level.swap(next);
    }
}
'''
with TemporaryDirectory(prefix="ht-poly-", dir=".") as name:
    p = Path(name).resolve()
    (p/"run.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","run.cpp","-o","run"],
                   cwd=p,check=True,timeout=35)
    subprocess.run(["./run"],cwd=p,check=True,timeout=245)
```

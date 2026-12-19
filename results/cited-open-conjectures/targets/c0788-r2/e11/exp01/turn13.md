```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using H=array<int,18>;
using V=array<int,5>;
using DP=array<unsigned,19>;
constexpr unsigned ALL=(1u<<18)-1;
const int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17};
V F[2][9][9];
int pc(unsigned m){return __builtin_popcount(m);}
unsigned rot(unsigned m,int t){return ((m<<t)&ALL)|(m>>(18-t));}
int pure[9][9];
void tables(){
    for(auto &a:F)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(auto &a:pure)fill(a,a+9,19);
    for(unsigned m=1;m<=ALL;++m){
        int c=pc(m);if(c>8)continue;
        bool mixed=(m&(ALL/3)) && (m&(ALL^(ALL/3)));
        DP d{};d[0]=1;int old=0;
        for(int x=0;x<18;++x)if(m>>x&1)
            for(int k=++old;k>0;--k)d[k]|=rot(d[k-1],x);
        for(int k=0;k<=c;++k){
            if(!mixed)pure[c][k]=min(pure[c][k],pc(d[k]));
            for(int j=0;j<5;++j){
                unsigned w=0;
                for(unsigned z=d[k];z;z>>=ds[j])w|=z&((1u<<ds[j])-1);
                int a=pc(w)-1;
                F[0][c][k][j]=min(F[0][c][k][j],a);
                if(mixed)F[1][c][k][j]=min(F[1][c][k][j],a);
            }
        }
    }
}
int mark,cap,rem0,top;
vector<int> ys;
DP forbidden;
H h{};
set<H> marked;
I nodes,leaves,gates;
void leaf(){
    ++leaves;H q{},best=h;
    for(int u:units){
        for(int y=0;y<18;++y)q[u*y%18]=h[y];
        best=min(best,q);
    }
    marked.insert(best);
}
bool valid(const DP& d,int n,int y){
    for(int k=1;k<=min(top,n+1);++k)
        if(forbidden[k]&rot(d[k-1],y))return false;
    return true;
}
void walk(int i,int rem,const DP&pre){
    ++nodes;if(!rem){leaf();return;}
    if((15-i)*cap<rem)return;
    int y=ys[i],lo=max(0,rem-(14-i)*cap),hi=min(cap,rem);
    DP d=pre;
    for(int a=0;a<=hi;++a){
        h[y]=a;if(a>=lo)walk(i+1,rem-a,d);
        if(a==hi || !valid(d,rem0-rem+a,y))break;
        for(int k=min(top,rem0-rem+a+1);k>0;--k)d[k]|=rot(d[k-1],y);
    }
    h[y]=0;
}
I score(const H&q){
    I d[19][18]{};d[0][0]=1;int n=0;
    for(int y=0;y<18;++y)for(int a=0;a<q[y];++a)
        for(int k=min(18,++n);k>0;--k)for(int z=0;z<18;++z)
            d[k][z]+=d[k-1][(18+z-y)%18];
    I s=0;for(int z=0;z<18;++z)
        s+=d[18][z]*(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
    return s;
}
void mixed8(){
    mark=8;
    for(int b=2;b<=mark;++b){
        marked.clear();nodes=leaves=gates=0;
        for(int a:{1,2,3,6,9})for(cap=1;cap<=b;++cap)for(int t=1;t<18;++t){
            if(t==a)continue;
            // t is a third heaviest row. Normalize its position under
            // units fixing the two already marked rows.
            bool canonical=true;
            for(int u:units)if(u*a%18==a && u*t%18<t)canonical=false;
            if(!canonical)continue;
            rem0=37-mark-b-cap;if(15*cap<rem0)continue;
            forbidden={};top=0;
            for(int k=0;k<=mark;++k)for(int j=0;j<=b;++j)for(int r=0;r<=cap;++r){
                int ell=18-k-j-r;if(ell<0 || ell>rem0)continue;
                bool full=true;
                for(int l=0;l<5;++l)full&=
                    F[1][mark][k][l]+F[0][b][j][l]+F[0][cap][r][l]>=ds[l]-1;
                if(full){forbidden[ell]|=1u<<((18*18-a*j-t*r)%18);top=max(top,ell);}
            }
            if(forbidden[0]&1)continue;
            ++gates;ys.clear();for(int y=1;y<18;++y)if(y!=a && y!=t)ys.push_back(y);
            stable_sort(ys.begin(),ys.end(),[](int u,int v){
                auto key=[](int y){
                    for(int i=1;i<=cap;++i)if(forbidden[i]>>(i*y%18)&1)return i;
                    return 20;
                };return key(u)<key(v);
            });
            h={};h[0]=mark;h[a]=b;h[t]=cap;
            DP d{};d[0]=1;walk(0,rem0,d);
        }
        I neg=0,eq=0;map<int,I> hist;
        for(auto &q:marked){
            I s=score(q);
            if(s<=0){neg+=s<0;eq+=s==0;++hist[count_if(q.begin(),q.end(),[](int x){return x>0;})];}
        }
        printf("mixed 8, second=%d: anchor triples=%lld nodes=%lld leaves=%lld "
               "marked profiles=%zu S<0=%lld S=0=%lld; qualifying by support:",
               b,gates,nodes,leaves,marked.size(),neg,eq);
        for(auto p:hist)printf(" %d:%lld",p.first,p.second);puts("");fflush(stdout);
    }
}
void purepair(int c){
    unsigned forbid=0;
    for(int k=1;k<c;++k)if(pure[c][k]==9 && !(k&1))forbid|=1u<<((18-k)/2);
    printf("marked parity-pure c=%d, full-coset lengths:",c);
    for(int k=1;k<c;++k)if(pure[c][k]==9)printf(" %d",k);
    puts("");
    for(int b=(37-c-4+1)/2;b<=(37-c)/2;++b){
        array<int,9> p{};I bad=0;map<pair<int,int>,I> hist;
        set<array<int,9>> normalized;
        auto rec=[&](auto&&self,int t,int rem,array<unsigned,9>d)->void{
            if(!rem){
                ++bad;auto q=p;sort(q.rbegin(),q.rend());
                ++hist[{b-q[0],q[0]-q[1]}];
                bool ok=true;
                for(int u:{1,2,4,5,7,8}){
                    for(int j=0;j<9;++j)q[j]=p[u*j%9];
                    if(q<p)ok=false;
                }
                if(ok)normalized.insert(p);
                return;
            }
            if(t==9)return;
            for(int a=0;a<=rem;++a){
                p[t]=a;self(self,t+1,rem-a,d);
                bool hit=false;
                for(int k=8;k>0;--k){
                    d[k]|=((d[k-1]<<t)&511u)|(d[k-1]>>(9-t));
                    hit|=(forbid>>k)&d[k]&1;
                }
                if(hit)break;
            }
            p[t]=0;
        };
        array<unsigned,9>d{};d[0]=1;rec(rec,0,b,d);
        printf("  %d paired outsider labels: bad=%lld unit orbits=%zu "
               "(defects from plurality, plurality gap):",b,bad,normalized.size());
        for(auto p:hist)printf(" (%d,%d):%lld",p.first.first,p.first.second,p.second);
        puts("");
    }
}
int main(){
    tables();for(int c:{8,7,6})purepair(c);
    fflush(stdout);mixed8();
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"anchors"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```

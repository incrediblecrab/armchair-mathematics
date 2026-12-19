```python
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using P=array<int,8>;
using B=array<P,3>;
const int S=37;
vector<P> ps[S+1];
int sizep(P p){int s=0;for(int a:p)s+=a;return s;}
void gen(int s,int j,int mx,P &p,vector<P>&v){
    if(!s){v.push_back(p);return;}
    if(j==8)return;
    for(int z=min(mx,s);z*(8-j)>=s;--z){
        p[j]=z;gen(s-z,j+1,z,p,v);p[j]=0;
    }
}
struct Counter{
    P l,m,v,used{};
    int cell[8][128]{},cap,n=0;
    void rec(int i,int col,int hi){
        if(n==cap)return;
        while(i<8 && col<=l[i]){
            if(++i<8){col=v[i]; hi=i;}
        }
        if(i==8){++n;return;}
        int lo=(i && col>l[i-1])?cell[i-1][col]+1:0;
        for(int x=lo;x<=hi && n<cap;++x)
            if(used[x]<m[x] && (!x || used[x]<used[x-1])){
                ++used[x];cell[i][col]=x;
                rec(i,col-1,x);--used[x];
            }
    }
};
int lr(P l,P m,P v,int cap){
    for(int i=0;i<8;i++)if(l[i]>v[i] || m[i]>v[i])return 0;
    if(sizep(l)+sizep(m)!=sizep(v))return 0;
    Counter c{l,m,v,{}, {},cap};c.rec(0,v[0],0);return c.n;
}
int lr(B b,int cap){return lr(b[0],b[1],b[2],cap);}
vector<array<int,3>> horn(){
    P p[256]{};int r[256]{},size[256]{};
    for(int a=1;a<255;a++){
        int idx[8],k=0;
        for(int j=0;j<8;j++)if(a>>j&1)idx[k++]=j;
        r[a]=k;
        for(int j=0;j<k;j++)size[a]+=(p[a][k-1-j]=idx[j]-j);
    }
    vector<array<int,3>> h;
    for(int a=1;a<255;a++)for(int b=1;b<255;b++)if(r[a]==r[b])
        for(int c=1;c<255;c++)if(r[a]==r[c] && size[a]+size[b]==size[c] &&
              lr(p[a],p[b],p[c],2)==1)h.push_back({a,b,c});
    sort(h.begin(),h.end(),[&](auto x,auto y){
        auto key=[&](auto u){int k=r[u[0]];
            return make_tuple(min(k,8-k),size[u[2]],u[2],u[0],u[1]);};
        return key(x)<key(y);
    });
    return h;
}
bool dom(const B&b,const B&g){
    B d;
    for(int k=0;k<3;k++)for(int i=7;i>=0;i--){
        d[k][i]=b[k][i]-g[k][i];
        if(d[k][i]<(i==7?0:d[k][i+1]))return false;
    }
    return lr(d,1)!=0;
}
P dual(P a){P b{};for(int i=0;i<8;i++)b[i]=a[0]-a[7-i];return b;}
set<B> orbit(B b){
    set<B> o;
    B p={b[0],b[1],dual(b[2])};
    for(int k=0;k<2;k++){
        array<int,3> perm={0,1,2};
        do{
            P l=p[perm[0]],m=p[perm[1]],v=dual(p[perm[2]]);
            int z=sizep(l)+sizep(m)-sizep(v);
            if(z%8 || z<0)abort();
            for(int &x:v)x+=z/8;
            o.insert({l,m,v});
        }while(next_permutation(perm.begin(),perm.end()));
        for(P &a:p)a=dual(a);
    }
    return o;
}
void printb(const B&b){
    for(auto p:b){printf("(");for(int i=0;i<8;i++)printf("%s%d",i?",":"",p[i]);printf(")");}
}
int statistic(B b){
    int d=21;
    for(P p:b)for(int j=0;j<8;j++)for(int i=0;i<j;i++)d-=p[i]==p[j];
    return d;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    for(int s=0;s<=S;s++){P p{};gen(s,0,s,p,ps[s]);}
    auto H=horn();printf("Horn rows %zu\n",H.size());if(H.size()!=8499)abort();
    vector<B> seeds,added;
    set<B> known;
    for(int s=0;s<=15;s++){
        int hits=0,ng=0;
        for(int u=0;2*u<=s;u++)
        for(P l:ps[u])for(P m:ps[s-u]){
            if(l[7] || m[7] || (u*2==s && l>m))continue;
            for(P v:ps[s]){
                B b={l,m,v};
                if(lr(b,4)<4)continue;
                hits++;
                bool covered=false;
                for(auto &g:seeds)if(dom(b,g)){covered=true;break;}
                if(covered)continue;
                for(auto g:orbit(b))if(known.insert(g).second){
                    if(lr(g,4)!=4)abort();
                    seeds.push_back(g);ng++;
                }
            }
        }
        if(hits)printf("seed size %d hits %d new oriented orbit cuts %d\n",s,hits,ng);
    }
    map<P,array<short,256>> ss;
    for(auto &vs:ps)for(auto &p:vs){
        auto &t=ss[p];t[0]=0;
        for(int a=1;a<256;a++)t[a]=t[a&(a-1)]+p[__builtin_ctz(a)];
    }
    auto now=[](){return chrono::steady_clock::now();};
    auto start=now();
    for(int s=16;s<=S;s++){
        int total=0,small=0,reuse=0,newcut=0,low=0,vtested=0;
        map<int,int> ds,lc;
        set<array<int,3>> pats;
        for(const P &v:ps[s]){
            if(!v[7])continue;
            if(chrono::duration<double>(now()-start).count()>208){
                printf("PARTIAL size %d after %d outer shapes; strict %d, seed-covered %d, learned-covered %d, new %d, below-four %d\n",
                       s,vtested,total,small,reuse,newcut,low);return 0;
            }
            ++vtested;
            auto &z=ss.at(v);
            using Item=pair<const P*,const array<short,256>*>;
            vector<vector<Item>> good(s+1);
            for(int u=8;u<=s-8;u++)for(const P&p:ps[u]){
                if(p[7])continue;
                bool ok=true;for(int i=0;i<8;i++)if(p[i]>=v[i]){ok=false;break;}
                if(ok)good[u].push_back({&p,&ss.at(p)});
            }
            for(int u=8;u*2<=s;u++)
            for(auto a:good[u])for(auto b:good[s-u]){
                if(u*2==s && *a.first>*b.first)continue;
                auto &x=*a.second,&y=*b.second;
                bool ok=true;
                for(auto h:H)if(x[h[0]]+y[h[1]]<=z[h[2]]){ok=false;break;}
                if(!ok)continue;
                B t={*a.first,*b.first,v};++total;
                int d=statistic(t);ds[d]++;
                array<int,3> pat{};
                for(int k=0;k<3;k++)for(int j=0;j<7;j++)pat[k]|=(t[k][j]>t[k][j+1])<<j;
                pats.insert(pat);
                bool hit=false;
                for(auto &g:seeds)if(dom(t,g)){small++;hit=true;break;}
                if(hit)continue;
                for(auto &g:added)if(dom(t,g)){reuse++;hit=true;break;}
                if(hit)continue;
                int c=lr(t,4);
                if(c==4){
                    if(newcut<2){printf("new s=%d statistic=%d ",s,d);printb(t);puts("");}
                    newcut++;
                    for(auto g:orbit(t))if(known.insert(g).second)added.push_back(g);
                }else{
                    low++;lc[10*d+c]++;
                    if(c==3 && d>=2 && lc[10*d+c]==1){
                        printf("first base-three at s=%d statistic=%d ",s,d);printb(t);
                        for(int M=2;M<=3;M++){
                            B w=t;for(P&p:w)for(int&k:p)k*=M;
                            printf(" F(%d)=%d",M,lr(w,1000000000));
                        }
                        puts("");
                    }
                }
            }
        }
        printf("size=%d strict=%d patterns=%zu seedCovered=%d learnedCovered=%d new=%d belowFour=%d stats",s,total,pats.size(),small,reuse,newcut,low);
        for(auto kv:ds)printf(" %d:%d",kv.first,kv.second);
        printf("; belowFour[10*stat+c]");for(auto kv:lc)printf(" %d:%d",kv.first,kv.second);
        puts("");
    }
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"experiment.cc"
    f.write_text(src)
    exe=str(Path(d)/"experiment")
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(f),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```

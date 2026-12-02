```python
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path

seed = [10, 73, 56, 3, 97, 22, 52]
tails, heads = (0, 1, 3), (2, 4, 5, 6)
interfaces = []
for rows in itertools.product(itertools.combinations(heads, 2), repeat=3):
    if tuple(sum(v in r for r in rows) for v in heads) == (2, 1, 1, 2):
        interfaces.append([sum(1 << v for v in r) for r in rows])

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,14>;
using E=pair<int,int>;
const int ALL=(1<<14)-1;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
A transpose(const A& a){
    A b{}; for(int i=0;i<14;i++) for(int m=a[i];m;m&=m-1)b[ix(m)]|=1<<i;
    return b;
}
bool reach(const A& a,int live){
    int seen=live&-live, todo=seen;
    while(todo){int u=ix(todo);todo&=todo-1;
        int add=a[u]&live&~seen; seen|=add; todo|=add;}
    return seen==live;
}
int deletionChecks(const A& a){
    A b=transpose(a); int good=0;
    for(int s=0;s<(1<<14);s++)if(pc(s)<=2){
        int live=ALL^s;good+=reach(a,live)&&reach(b,live);
    }
    return good;
}
// For every nonempty subset of shore, test its boundary in a.
// A tight boundary with a uniquely reached opposite-shore vertex
// witnesses that crossing arc; transpose the result back if needed.
bool side(const A& a,int shore,bool score,bool reversed,A& critical){
    int units[8],sz=0;
    for(int m=shore;m;m&=m-1)units[sz++]=m&-m;
    int sets[256]={},nbr[256]={},twice[256]={};
    for(int i=1;i<(1<<sz);i++){
        int p=i&(i-1), bit=units[ix(i)], row=a[ix(bit)];
        sets[i]=sets[p]|bit; nbr[i]=nbr[p]|row;
        int boundary=nbr[i]&~sets[i], k=pc(boundary);
        if(k<3)return false;
        if(!score)continue;
        twice[i]=twice[p]|(nbr[p]&row);
        if(k!=3)continue;
        int targets=boundary&~shore&~twice[i];
        if(!targets)continue;
        for(int m=sets[i];m;m&=m-1){
            int u=ix(m), hits=a[u]&targets;
            if(!reversed)critical[u]|=hits;
            else for(;hits;hits&=hits-1)critical[ix(hits)]|=1<<u;
        }
    }
    return true;
}
bool forest(const vector<E>& heavy,int omit){
    int par[14]; for(int i=0;i<14;i++)par[i]=i;
    auto root=[&](int a){while(a!=par[a])a=par[a];return a;};
    for(int i=0;i<(int)heavy.size();i++)if(!(omit>>i&1)){
        auto [u,v]=heavy[i];u=root(u);v=root(v);
        if(u==v)return false;
        par[u]=v;
    }
    return true;
}
int main(){
    int base[7],n; for(int &a:base)cin>>a;
    cin>>n;vector<array<int,3>> ms(n);for(auto& r:ms)for(int& a:r)cin>>a;
    long long hist[12]={},raw=0,legalForest=0;
    int best=-1,bX=0;A bestRows{},bestCrit{};
    int tt[3]={0,1,3};
    for(auto M:ms)for(auto N:ms){
        A a{}; for(int i=0;i<7;i++){a[i]=base[i];a[i+7]=base[i]<<7;}
        for(int i=0;i<3;i++){a[tt[i]]|=M[i]<<7;a[tt[i]+7]|=N[i];}
        A at=transpose(a);int X=0,Y=0;
        for(int i=0;i<14;i++){
            if(pc(a[i])==3)X|=1<<i;
            if(pc(at[i])==3)Y|=1<<i;
        }
        assert(pc(X)==8 && pc(Y)==6 && (X^Y)==ALL);
        vector<E> light,heavy;
        for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(a[i]>>j&1){
            if((X>>i&1)&&(Y>>j&1))light.push_back({i,j});
            if((Y>>i&1)&&(X>>j&1))heavy.push_back({i,j});
        }
        assert(light.size()==6 && heavy.size()==14);
        for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)for(int k=j+1;k<14;k++){
            raw+=120;
            if(!forest(heavy,(1<<i)|(1<<j)|(1<<k)))continue;
            for(int f=0;f<6;f++)for(int g=f+1;g<6;g++)for(int h=g+1;h<6;h++){
                int l[3]={f,g,h}, z[3]={i,j,k};
                do{
                    A d=a;bool ok=true;
                    for(int t=0;t<3;t++){
                        auto [x,y]=light[l[t]];auto [v,w]=heavy[z[t]];
                        if(x==w || y==v || (d[x]>>w&1) || (d[v]>>y&1)){ok=false;break;}
                        d[x]^=(1<<y)|(1<<w);d[v]^=(1<<w)|(1<<y);
                    }
                    if(!ok)continue;
                    ++legalForest;
                    A dt=transpose(d),crit{};
                    if(!side(d,X,false,false,crit)||!side(dt,Y,false,true,crit)||
                       !side(d,Y,true,false,crit)||!side(dt,X,true,true,crit))continue;
                    // If a nonstrong cut has L meeting X and R meeting Y,
                    // the first two side tests require >=4 distinct X->Y
                    // arcs. Only three exist. All other cuts were tested.
                    int sc=0;for(int m:crit)sc+=pc(m);
                    hist[sc]++;
                    if(sc>best){best=sc;bX=X;bestRows=d;bestCrit=crit;}
                }while(next_permutation(z,z+3));
            }
        }
    }
    cout<<"interfaces_per_direction "<<n<<" switch_recipes "<<raw
        <<" loopless_simple_forest_recipes "<<legalForest<<"\n";
    cout<<"3strong_recipe_histogram"; for(int i=0;i<12;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];
    cout<<"\nsplice_max "<<best<<"\n";
    if(best<0)return 0;
    int checked=deletionChecks(bestRows);
    cout<<"X_mask "<<bX<<" rows";for(int m:bestRows)cout<<" "<<m;
    cout<<"\nvertex_deletions_passed "<<checked<<"/106\n";assert(checked==106);
    int H=0,criticalCount=0,removable=0;
    for(int u=0;u<14;u++)for(int m=bestRows[u];m;m&=m-1){
        int v=ix(m);A d=bestRows;d[u]^=1<<v;
        bool critical=deletionChecks(d)<106;
        bool heavy=!(bX>>u&1)&&(bX>>v&1);
        H+=heavy;criticalCount+=heavy&&critical;removable+=!critical;
        assert(critical==(heavy?bool(bestCrit[u]>>v&1):true));
        if(heavy&&critical){
            A dt=transpose(d);
            for(int s=0;s<=ALL;s++)if(pc(s)==2&&!(s&((1<<u)|(1<<v)))){
                int live=ALL^s;
                if(reach(d,live)&&reach(dt,live))continue;
                int L=1<<u,last;
                do{last=L;for(int w=last;w;w&=w-1)L|=d[ix(w)]&live;}while(L!=last);
                assert(!(L>>v&1));
                cout<<"critical "<<u<<"->"<<v<<" Lmask "<<L<<" Smask "<<s<<"\n";break;
            }
        }
    }
    cout<<"heavy_critical "<<criticalCount<<"/"<<H<<" removable "<<removable<<"\n";
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "splice")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    data = [*seed, len(interfaces), *(v for row in interfaces for v in row)]
    subprocess.run([exe], input=" ".join(map(str, data)), text=True, check=True,
                   timeout=265)
```

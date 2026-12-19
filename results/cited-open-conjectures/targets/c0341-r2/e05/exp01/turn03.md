```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from importlib.util import find_spec

print("Tools:", {s: shutil.which(s) for s in ("g++","clang++","lrs","cddexec","normaliz","z3")}, flush=True)
print("Modules:", {s: bool(find_spec(s)) for s in ("cdd","ppl","z3","highspy","pysat")}, flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int bit(U x){return __builtin_ctzll(x);}
int idx[7][7],u[15],v[15],L[15],base[15],par;
set<int> cycles;
vector<pair<int,int>> oc;
void dfs(int first,int last,int used,int mask){
    for(int w=first;w<7;w++)if(idx[last][w]>=0){
        int e=1<<idx[last][w];
        if(w==first && pc(used)>=3)cycles.insert(mask|e);
        if(w>first && !(used>>w&1))dfs(first,w,used|(1<<w),mask|e);
    }
}
struct Target{
    int n,ap[4]; U trans[8][35],table[8][5][128],full;
    Target(bool kg){
        vector<int> val;
        if(kg){for(int s=0;s<128;s++)if(pc(s)==3)val.push_back(s);}
        else for(int i=0;i<7;i++)val.push_back(i);
        n=val.size();full=(U(1)<<n)-1;
        for(int d=0;d<4;d++){
            ap[d]=d;
            if(kg){ap[d]=0;while(pc(val[0]^val[ap[d]])!=2*d)ap[d]++;}
        }
        for(int l=1;l<=7;l++){
            for(int i=0;i<n;i++){
                U t=0;
                for(int j=0;j<n;j++){
                    bool ok=false;
                    if(kg){int D=pc(val[i]^val[j]);ok=(l%2?7-D:D)<=l;}
                    else for(int z=-l;z<=l;z+=2)if((i+z-j+21)%7==0)ok=true;
                    if(ok)t|=U(1)<<j;
                }
                trans[l][i]=t;
            }
            for(int g=0;g<(n+6)/7;g++){
                table[l][g][0]=0;
                for(int m=1;m<128;m++){
                    int j=7*g+bit(m);
                    table[l][g][m]=table[l][g][m&(m-1)]|(j<n?trans[l][j]:0);
                }
            }
        }
    }
    U step(int l,U x)const{
        U y=0;
        for(int g=0;x;g++,x>>=7)y|=table[l][g][x&127];
        return y;
    }
    bool accepts()const{
        for(int a:ap){
            U dom[5];
            int b=0;
            for(int i=0;i<5;i++){
                dom[i]=trans[L[5+i]][0]&trans[L[10+i]][a];
                if(__builtin_popcountll(dom[i])<__builtin_popcountll(dom[b]))b=i;
            }
            for(U z=dom[b];z;z&=z-1){
                int j=bit(z);U x=U(1)<<j;
                for(int t=0;t<4 && x;t++){
                    int i=(b+t)%5;
                    x=step(L[i],x)&dom[(i+1)%5];
                }
                if(x&trans[L[(b+4)%5]][j])return true;
            }
        }
        return false;
    }
};
Target small(false), big(true);
unordered_set<U> seen;
uint64_t states=0,branches=0,c7=0,kg=0,res=0;
vector<array<int,15>> residuals;
void visit(int p,int r,int s){
    U key=p|(U(r)<<15)|(U(s)<<30);
    if(!seen.insert(key).second)return;
    ++states;
    int bad=0,g=9;
    for(auto [c,h]:oc){
        int z=h+2*(pc(c&p)+pc(c&r)+pc(c&s));
        if(z<g){g=z;bad=c;if(g==3)break;}
    }
    if(g>=7){
        if(small.accepts()){c7++;return;}
        if(big.accepts()){kg++;return;}
    }
    if(!bad){
        res++;
        if(residuals.size()<10){
            array<int,15> a;copy(L,L+15,a.begin());residuals.push_back(a);
        }
        return;
    }
    branches++;
    while(bad){
        int i=bit(bad),b=1<<i;bad-=b;
        L[i]+=2;assert(L[i]<=6+((par>>i)&1));
        if(!(p&b))visit(p|b,r,s);
        else if(!(r&b))visit(p,r|b,s);
        else visit(p,r,s|b);
        L[i]-=2;
    }
}
int main(){
    fill(&idx[0][0],&idx[0][0]+49,-1);
    for(int i=0;i<15;i++){
        u[i]=i%5;v[i]=i<5?(i+1)%5:(i<10?5:6);
        idx[u[i]][v[i]]=idx[v[i]][u[i]]=i;
    }
    for(int i=0;i<7;i++)dfs(i,i,1<<i,0);
    vector<int> cs(cycles.begin(),cycles.end());
    sort(cs.begin(),cs.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
    vector<bool> done(32768,false);int orbits=0,labeled=0;
    auto start=chrono::steady_clock::now();
    for(par=32767;par>=0;par--){
        if(done[par])continue;
        orbits++;
        for(int a=0;a<5;a++)for(int d:{1,4})for(int s:{0,1}){
            int f[7];for(int i=0;i<5;i++)f[i]=(a+d*i)%5;
            f[5]=5+s;f[6]=6-s;int o=0;
            for(int i=0;i<15;i++)if(par>>i&1)o|=1<<idx[f[u[i]]][f[v[i]]];
            if(!done[o]){done[o]=true;labeled++;}
        }
        oc.clear();seen.clear();
        for(int i=0;i<15;i++)base[i]=L[i]=2-(par>>i&1);
        for(int c:cs){int t=pc(c&par),h=2*pc(c)-t;if((t&1)&&h<9)oc.push_back({c,h});}
        visit(0,0,0);
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>215)break;
    }
    cout<<"k=3 orbits "<<orbits<<" labeled parities "<<labeled<<" cycles "<<cs.size()
        <<" states "<<states<<" branch "<<branches<<" C7 "<<c7<<" KG(7,3) only "<<kg
        <<" admissible without a (7:3) certificate "<<res<<"\n";
    for(auto a:residuals){for(int l:a)cout<<l<<" ";cout<<"\n";}
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory(prefix="bip3-") as t:
        exe=str(Path(t)/"search")
        subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],input=src,text=True,check=True)
        subprocess.run([exe],check=True,timeout=265)
```

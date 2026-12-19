```python
from pathlib import Path
import json, subprocess
w = Path("sivaraman14-33f60_fp").resolve()
for n in range(7, 11):
    gs = json.loads((w/f"F{n}.json").read_text())
    (w/f"F{n}.txt").write_text("".join(" ".join(map(str,g))+"\n" for g in gs))

(w/"root.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U s){return __builtin_popcount(s);}
int id(U b){return __builtin_ctz(b);}
U bit(int i){return 1u<<i;}
#define EACH(i,s) for(U _s##i=(s), i; _s##i && ((i=id(_s##i)),true); _s##i&=_s##i-1)
struct Graph {
    U a[22]={}; int n=0;
    void append(U m){assert(!(m>>n)); a[n]=m; EACH(i,m)a[i]|=bit(n); ++n;}
    U comp(int v,U allowed)const{
        U b=bit(v),seen=b;
        while(b){U s=0; EACH(i,b)s|=a[i]; b=s&allowed&~seen; seen|=b;}
        return seen;
    }
    bool path(int i,U allowed,int t)const{
        U m=a[i]&allowed; if(t==1)return m;
        allowed&=~a[i];
        EACH(j,m)if(path(j,allowed,t-1))return true;
        return false;
    }
    bool p6()const{
        U all=bit(n)-1;
        for(int i=n-1;i>=0;i--)if(path(i,all^bit(i),5))return true;
        return false;
    }
    bool folded()const{
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
          if(i!=j && !(a[i]&~(a[j]|bit(j))))return true;
        return false;
    }
};
struct Root {
    Graph base; int f,d; U full,hard[3],nh=0,eligible=0;
    vector<U> dil;
    vector<U> m,h;
    Root(const Graph& F):base(F),f(F.n),d(13-F.n),full(bit(f)-1),dil(1<<f){
        for(int i=0;i<f;++i)if(pc(F.a[i])<d)eligible|=bit(i);
        for(U s=1;s<=full;s++){
            U b=s&-s; dil[s]=dil[s^b]|F.a[id(b)]|b;
        }
        for(U left=full;left;){
            U c=F.comp(id(left),left);left&=~c;
            if(!dilatable(F,c))hard[nh++]=c;
        }
        base.append(0); // u=f
    }
    // A cop confined to the currently exposed induced graph; robber confined to R.
    bool dilatable(const Graph& g,U R)const{
        U s[22],t[22];
        for(int i=0;i<g.n;i++)if(!(s[i]=R&~(g.a[i]|bit(i))))return true;
        for(;;){
            for(int i=0;i<g.n;i++)t[i]=dil[s[i]];
            bool changed=false;
            for(int i=0;i<g.n;i++){
                U x=s[i]&t[i]; EACH(j,g.a[i])x&=t[j];
                if(!x)return true;
                changed|=(x!=s[i]);s[i]=x;
            }
            if(!changed)return false;
        }
    }
    U surviving(const Graph& g,U prior)const{
        U next=0;EACH(i,prior)if(!dilatable(g,hard[i]))next|=bit(i);
        return next;
    }
    bool singles(){
        assert(nh>0);
        for(int i=0;i<f;i++)if(!base.a[i])return false; // folds onto u
        for(U x=1;x<=full;x++)if(!(x&~eligible)&&pc(x)<d){
            Graph g=base;g.append(x|bit(f));
            if(g.p6())continue;
            U s=surviving(g,bit(nh)-1);
            if(s){m.push_back(x);h.push_back(s);}
        }
        return !m.empty();
    }
    bool capacity(U x,U y)const{
        EACH(i,x&y)if(pc(base.a[i])+2>d)return false;
        return true;
    }
    U pairtype(int i,int j)const{
        U x=m[i],y=m[j],prior=h[i]&h[j],out=0;
        if(!prior||!capacity(x,y))return 0;
        Graph g=base;g.append(x|bit(f));
        for(int edge=0;edge<=1;edge++){
            if(edge && (pc(x)+2>d || pc(y)+2>d))continue;
            Graph k=g;k.append(y|bit(f)|(edge?bit(f+1):0));
            if(!k.p6() && surviving(k,prior))out|=bit(edge);
        }
        return out;
    }
};
''')
(w/"survey.cpp").write_text(r'''
#include "root.hpp"
int main(){
    for(int f:{10,9,8,7}){
        ifstream file("F"+to_string(f)+".txt");
        long long seeds=0,viable=0,masks=0,pairs=0,both=0;
        int maxm=0;map<int,int> hist;
        for(Graph F;file>>F.a[0];){
            F.n=f;for(int i=1;i<f;i++)file>>F.a[i]; ++seeds;
            Root r(F);
            if(!r.singles())continue;
            ++viable;masks+=r.m.size();maxm=max(maxm,int(r.m.size()));
            hist[r.m.size()/10]++;
            for(int i=0;i<(int)r.m.size();i++)for(int j=i;j<(int)r.m.size();j++){
                U b=r.pairtype(i,j);pairs+=bool(b);both+=(b==3);
            }
        }
        cout<<"d="<<13-f<<" seeds="<<seeds<<" single_viable="<<viable
            <<" masks="<<masks<<" max="<<maxm<<" viable_unordered_pairs_with_repetition="<<pairs
            <<" ambiguous="<<both<<" mask_count_decades:";
        for(auto [b,n]:hist)cout<<" "<<b<<":"<<n;
        cout<<endl;
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3","survey.cpp","-o","survey"],cwd=w,check=True)
subprocess.run([str(w/"survey")],cwd=w,check=True,timeout=275)
```

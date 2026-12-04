```python
from pathlib import Path
import pickle, shutil, subprocess
w = Path("quad-annuli-5j026yuq").resolve()
with (w/"cores.pkl").open("rb") as f:
    cores = pickle.load(f)
(w/"cores.txt").write_text("".join(
    str(len(F))+" "+" ".join(str(x) for f in F for x in f)+"\n" for F in cores
))
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=unsigned;
using F3=array<int,3>;
using M=uint16_t;
int pc(U x){return __builtin_popcount(x);}
int sat(int m){return pc(m)>=3?15:m;}
struct P{
    int meta=0;
    array<vector<M>,256> a;
    void add(int h,M m){
        auto &v=a[h];
        for(auto t:v) if((t&m)==m) return;
        v.erase(remove_if(v.begin(),v.end(),[m](M t){return (m&t)==t;}),v.end());
        v.push_back(m);
    }
    int size()const{int n=0;for(auto &v:a)n+=v.size();return n;}
};
bool contains(const P &b,const P &s){
    if(b.meta!=s.meta)return false;
    for(int h=0;h<256;h++)for(M t:s.a[h]){
        bool ok=false;
        for(M u:b.a[h])if((t&u)==t){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
bool rgs(int h){
    int mx=-1;
    for(int i=0;i<4;i++){int c=h>>(2*i)&3;if(c>mx+1)return false;mx=max(mx,c);}
    return true;
}
P orient(const P &p,int d){
    P q;
    int pos[4];
    for(int i=0;i<4;i++){
        pos[i]=(d/2+((d%2)?4-i:i))%4;
        if(p.meta>>pos[i]&1)q.meta|=1<<i;
    }
    for(int i=0;i<2;i++)if(p.meta>>(4+(pos[i]%2))&1)q.meta|=1<<(4+i);
    for(int h=0;h<256;h++)if(!p.a[h].empty()){
        int col[4]={-1,-1,-1,-1},next=0,g=0;
        for(int i=0;i<4;i++){
            int c=h>>(2*pos[i])&3;
            if(col[c]<0)col[c]=next++;
            g|=col[c]<<(2*i);
        }
        for(int &c:col)if(c<0)c=next++;
        int lut[16]={};
        for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)lut[m]|=1<<col[j];
        for(M t:p.a[h]){
            int s=0;
            for(int i=0;i<4;i++)s|=lut[(t>>(4*pos[i]))&15]<<(4*i);
            q.a[g].push_back(s);
        }
    }
    return q;
}
struct Member{int id,mark;array<P,8> variants;};
vector<Member> basis;
struct Row{int rainbow,bad,h;M masks;};
struct Disk{
    int n,base=0;
    vector<int> touch;
    vector<Row> rows;
    vector<pair<int,int>> maxima;
    Disk(const vector<F3>&F){
        int adj[16]={};
        n=0;
        for(auto f:F){
            int m=0;
            for(int i:f){m|=1<<i;n=max(n,i+1);}
            touch.push_back(m);
            for(int i:f)adj[i]|=m^(1<<i);
        }
        assert(n<=10);
        for(int i=0;i<4;i++)if(pc(adj[i])==2)base|=1<<i;
        if(adj[0]&4)base|=16;
        if(adj[1]&8)base|=32;
        vector<bool> seen(1<<n);seen[0]=true;
        for(int f:touch)for(int s=(1<<n)-1;s>=0;s--)if(seen[s])seen[s|f]=true;
        for(int s=0;s<(1<<n);s++)if(seen[s]){
            int mark=0;
            for(int j=0;j<(int)F.size();j++)if((s&touch[j])==touch[j])mark|=1<<j;
            maxima.push_back({mark,s});
        }
        reverse(maxima.begin(),maxima.end());
        for(int h=0;h<256;h++)if(rgs(h)){
            for(int k=0;k<(1<<(2*(n-4)));k++){
                int colors=h|(k<<8),cm[4]={};
                for(int i=0;i<n;i++)cm[colors>>(2*i)&3]|=1<<i;
                int rainbow=0,bad=0;M masks=0;
                for(int j=0;j<(int)F.size();j++){
                    auto [a,b,c]=F[j];
                    int x=colors>>(2*a)&3,y=colors>>(2*b)&3,z=colors>>(2*c)&3;
                    if(x!=y&&y!=z&&x!=z)rainbow|=1<<j;
                }
                for(int i=0;i<n;i++){
                    int m=0;
                    for(int t=0;t<4;t++)if(adj[i]&cm[t])m|=1<<t;
                    if(i<4)masks|=sat(m)<<(4*i);
                    else if(pc(m)<min(pc(adj[i]),3))bad|=1<<i;
                }
                rows.push_back({rainbow,bad,h,masks});
            }
        }
    }
    P profile(int mark,int s)const{
        P p;p.meta=base&~(s&15);
        M add=0;for(int i=0;i<4;i++)if(s>>i&1)add|=15<<(4*i);
        for(auto &r:rows)if((mark&r.rainbow)==mark && !(r.bad&~s))
            p.add(r.h,r.masks|add);
        return p;
    }
};
bool covered(const P&p){
    for(auto &b:basis)for(auto &v:b.variants)if(contains(p,v))return true;
    return false;
}
void insert_basis(const P&p,int id,int mark){
    if(covered(p))return;
    Member entry;entry.id=id;entry.mark=mark;
    for(int d=0;d<8;d++)entry.variants[d]=orient(p,d);
    basis.erase(remove_if(basis.begin(),basis.end(),[&](const Member& b){
        for(auto&v:entry.variants)if(contains(b.variants[0],v))return true;
        return false;
    }),basis.end());
    basis.push_back(std::move(entry));
}
void dump(const char*path){
    ofstream out(path);
    for(auto &b:basis){
        auto &p=b.variants[0];
        out<<b.id<<" "<<b.mark<<" "<<p.meta<<" "<<p.size();
        for(int h=0;h<256;h++)for(auto t:p.a[h])out<<" "<<((h<<16)|t);
        out<<"\n";
    }
}
#ifndef LIB_ONLY
int main(int argc,char**argv){
    ifstream in("cores.txt");
    int count=atoi(argv[1]),sz;long long tests=0;
    for(int id=0;id<count && in>>sz;id++){
        vector<F3> F(sz);for(auto&f:F)for(int&x:f)in>>x;
        Disk g(F);
        for(auto [mark,s]:g.maxima){
            P p=g.profile(mark,s);
            insert_basis(p,id,mark);tests++;
        }
    }
    cout<<"seed representatives tested "<<tests<<"; minimal profiles "<<basis.size()<<"\n";
    for(auto &b:basis)cout<<b.id<<":"<<b.mark<<" meta="<<b.variants[0].meta<<" states="<<b.variants[0].size()<<"\n";
    dump("basis.txt");
}
#endif
'''
(w/"profile.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"
subprocess.run([cc,"-std=c++17","-O3","profile.cpp","-o","profile"],cwd=w,check=True)
print(subprocess.check_output(["./profile","114"],cwd=w,text=True,timeout=240))
```

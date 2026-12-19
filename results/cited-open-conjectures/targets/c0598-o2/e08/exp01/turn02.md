```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="p6-order23-"))
print("Workspace for subsequent runs:", work, flush=True)
(work/"graph.hpp").write_text(r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M = uint32_t;
inline M bit(int i){return M(1)<<i;}
inline int pc(M x){return __builtin_popcount(x);}
inline int id(M x){return __builtin_ctz(x);}
inline M pop(M &x){M b=x&-x; x^=b; return b;}
struct G {
    int n=0;
    array<M,24> a{};
    M full() const {return bit(n)-1;}
    void add(M x){
        assert(!(x&~full()));
        a[n]=x;
        while(x) a[id(pop(x))]|=bit(n);
        ++n;
    }
    void delLast(){
        --n;
        M x=a[n];
        while(x) a[id(pop(x))]^=bit(n);
        a[n]=0;
    }
    int delta() const {
        int d=0;
        for(int i=0;i<n;++i)d=max(d,pc(a[i]));
        return d;
    }
    M component(M m) const {
        if(!m)return 0;
        M seen=m&-m,front=seen;
        while(front){
            M more=0;
            while(front)more|=a[id(pop(front))];
            front=more&m&~seen;
            seen|=front;
        }
        return seen;
    }
    bool p6at(int u) const {
        M U=a[u], aa=U;
        while(aa){
            int i=id(pop(aa)); M A=a[i], bb=A&~(U|bit(u));
            while(bb){
                int j=id(pop(bb)); M B=a[j], cc=B&~(U|A|bit(u)|bit(i));
                while(cc){
                    int k=id(pop(cc)); M C=a[k];
                    M L=U&~(A|B|C), R=C&~(U|A|B);
                    M far=full()&~(U|A|B|C);
                    M t=L;
                    while(t){
                        M e=a[id(pop(t))];
                        if((e&far)||(R&~e))return true;
                    }
                    t=R;
                    while(t)if(a[id(pop(t))]&far)return true;
                }
            }
        }
        return false;
    }
    string encode(const array<int,24> &p) const {
        string s(1,char(63+n)); int acc=0,k=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i){
            acc=2*acc+!!(a[p[i]]&bit(p[j]));
            if(++k==6){s+=char(63+acc);k=acc=0;}
        }
        if(k)s+=char(63+(acc<<(6-k)));
        return s;
    }
    string raw() const {
        array<int,24> p{};
        for(int i=0;i<n;++i)p[i]=i;
        return encode(p);
    }
    static G decode(const string &s){
        G g; int z=0;
        for(int j=0;j<int(s[0])-63;++j){
            M x=0;
            for(int i=0;i<j;++i,++z)
                if(((s[1+z/6]-63)>>(5-z%6))&1)x|=bit(i);
            g.add(x);
        }
        return g;
    }
    using P=array<M,24>;
    void canon(P p,int q,string &best) const {
        for(;;){
            int before=q;
            for(int t=0;t<q && q<n;++t){
                M split=p[t];
                P np{}; int nq=0;
                for(int s=0;s<q;++s){
                    M cell=p[s];
                    if(!(cell&(cell-1))){np[nq++]=cell;continue;}
                    M bins[24]={}, used=0;
                    while(cell){
                        M b=pop(cell);
                        int k=pc(a[id(b)]&split);
                        bins[k]|=b;
                        used|=bit(k);
                    }
                    while(used)np[nq++]=bins[id(pop(used))];
                }
                if(nq!=q){p=np;q=nq;break;}
            }
            if(q==before)break;
        }
        if(q==n){
            array<int,24> order{};
            for(int i=0;i<n;++i)order[i]=id(p[i]);
            string s=encode(order);
            if(best.empty()||s<best)best=s;
            return;
        }
        int at=-1;
        for(int i=0;i<q;++i)if(pc(p[i])>1 && (at<0||pc(p[i])<pc(p[at])))at=i;
        M left=p[at];
        while(left){
            M b=pop(left),scan=left;
            int v=id(b);
            while(scan){
                M c=pop(scan);
                if(!((a[v]^a[id(c)])&~(b|c)))left^=c;
            }
            P pp=p;
            for(int j=q;j>at+1;--j)pp[j]=p[j-1];
            pp[at]=b;pp[at+1]=p[at]^b;
            canon(pp,q+1,best);
        }
    }
    string key() const {
        if(!n)return "?";
        P p{};p[0]=full();string s;canon(p,1,s);return s;
    }
    bool copwin(M s) const {
        while(s&(s-1)){
            M scan=s,kill=0;
            while(scan&&!kill){
                M b=pop(scan),vN=(a[id(b)]|b)&s,t=vN^b;
                while(t){
                    M c=pop(t);
                    if(!(vN&~(a[id(c)]|c))){kill=b;break;}
                }
            }
            if(!kill)return false;
            s^=kill;
        }
        return true;
    }
    bool hardOutside() const {
        M s=full();
        while(s){
            M c=component(s);s^=c;
            if(!copwin(c))return true;
        }
        return false;
    }
};
''')
(work/"bases.cpp").write_text(r'''
#include "graph.hpp"
#include <cstdio>
int main(int argc,char **argv){
    int stop=argc>1?stoi(argv[1]):12;
    {ofstream f("base0.g6");f<<"?\n";}
    for(int n=1;n<=stop;++n){
        string out="base"+to_string(n)+".g6", hard="hard"+to_string(n)+".g6";
        if(ifstream(out).good())continue;
        int cap=n<=7?7:n<=9?6:n==10?5:n==11?4:3;
        ifstream in("base"+to_string(n-1)+".g6");
        if(!in)return 2;
        ofstream fo(out+".part"),fh(hard+".part");
        unordered_set<string> seen;
        size_t tested=0,passed=0,nh=0;
        string row;
        while(in>>row){
            G g=G::decode(row);
            int d=g.delta();
            if(d>cap)continue;
            M sat=0,high=0;
            for(int i=0;i<g.n;++i){
                int di=pc(g.a[i]);
                if(di==cap)sat|=bit(i);
                if(di==d)high|=bit(i);
            }
            M allow=g.full()^sat,X=allow;
            for(;;){
                int k=pc(X);
                if(k<=cap && k>=d+!!(X&high)){
                    ++tested;
                    g.add(X);
                    if(!g.p6at(n-1)){
                        ++passed;
                        string s=g.key();
                        if(seen.insert(s).second){
                            fo<<s<<'\n';
                            if(g.hardOutside()){fh<<s<<'\n';++nh;}
                        }
                    }
                    g.delLast();
                }
                if(!X)break;
                X=(X-1)&allow;
            }
        }
        fo.close();fh.close();
        if(rename((hard+".part").c_str(),hard.c_str())||
           rename((out+".part").c_str(),out.c_str()))return 3;
        cout<<"outside order="<<n<<" degree cap="<<cap<<" max-vertex extensions="
            <<tested<<" P6-free extensions="<<passed<<" distinct="<<seen.size()
            <<" with a non-cop-win component="<<nh<<endl;
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3","-o","bases","bases.cpp"],cwd=work,check=True)
try:
    subprocess.run(["./bases","12"],cwd=work,check=True,timeout=265)
except subprocess.TimeoutExpired:
    print("Partial run; only completed .g6 levels count.", flush=True)
```

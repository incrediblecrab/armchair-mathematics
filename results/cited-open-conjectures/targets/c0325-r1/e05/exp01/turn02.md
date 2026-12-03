```python
import json
import subprocess
from collections import Counter

with open("wire18_spectra.json") as f:
    spectra = json.load(f)
allowed = set()
for key, signatures in spectra.items():
    a, b = map(int, key.split(","))
    for P, F, Q, G in signatures:
        for n, par, fin in [(a, P, F), (b, Q, G)]:
            # Size-2 finite pencils are determined by the pair budget.
            enc = lambda xs: "".join(chr(65+k) for k in sorted(xs))
            allowed.add((n, enc(par) + ":" + enc(k for k in fin if k >= 3)))
with open("wire18_allowed.txt", "w") as f:
    for n, key in sorted(allowed):
        print(n, key, file=f)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Edges=vector<int>;
using Colors=array<int,12>;
using ull=unsigned long long;
int pc(int m){return __builtin_popcount((unsigned)m);}
int low(int m){return __builtin_ctz((unsigned)m);}
bool twin(int i,int j,const Edges& e){
    int d=(1<<i)|(1<<j);
    for(int m:e) if(pc(m&d)==1 && !binary_search(e.begin(),e.end(),m^d))return false;
    return true;
}
Edges canon0(int n,const Edges& e,Colors c){
    static const int primes[]={2,3,5,7,11,13,17,19,23,29,31,37};
    while(true){
        array<vector<ull>,12> sig;
        for(int i=0;i<n;++i)sig[i].push_back(c[i]);
        for(int m:e){
            ull v=1;
            for(int t=m;t;t&=t-1)v*=primes[c[low(t)]];
            for(int t=m;t;t&=t-1)sig[low(t)].push_back(v);
        }
        array<int,12> ord{};
        for(int i=0;i<n;++i){
            sort(sig[i].begin()+1,sig[i].end());
            ord[i]=i;
        }
        sort(ord.begin(),ord.begin()+n,[&](int i,int j){return sig[i]<sig[j];});
        Colors d{}; int k=0;
        for(int i=0;i<n;++i){
            if(i && sig[ord[i]]!=sig[ord[i-1]])++k;
            d[ord[i]]=k;
        }
        if(k==n-1){
            Edges a;
            for(int m:e){
                int z=0;
                for(int t=m;t;t&=t-1)z|=1<<d[low(t)];
                a.push_back(z);
            }
            sort(a.begin(),a.end());return a;
        }
        if(c==d)break;
        c=d;
    }
    array<int,12> sz{};
    for(int i=0;i<n;++i)++sz[c[i]];
    int s=-1;
    for(int j=0;j<n;++j)if(sz[j]>1 && (s<0 || sz[j]<sz[s]))s=j;
    assert(s>=0);
    vector<int> tried; Edges best; bool first=true;
    for(int i=0;i<n;++i)if(c[i]==s){
        bool skip=false;
        for(int j:tried)if(twin(i,j,e)){skip=true;break;}
        if(skip)continue;
        tried.push_back(i); Colors d{};
        // Split a color in place, keeping a distinguished last color last.
        for(int j=0;j<n;++j)d[j]=c[j]+(c[j]>s || j==i);
        Edges z=canon0(n,e,d);
        if(first || z<best){best=move(z);first=false;}
    }
    return best;
}
Edges canonical(int n,Edges e,bool mark){
    sort(e.begin(),e.end());
    Colors c{};if(mark)c[n-1]=1;
    return canon0(n,e,c);
}
struct System{
    int n,all;
    Edges rich,lines;
    array<Edges,12> through;
    array<int,12> degree{},heavy{};
    System(int n_,const Edges& e):n(n_),all((1<<n)-1),rich(e),lines(e){
        array<int,12> partners{};
        for(int m:e)for(int t=m;t;t&=t-1){
            int i=low(t);partners[i]|=m;++heavy[i];
        }
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)
            if(!(partners[i]&(1<<j)))lines.push_back((1<<i)|(1<<j));
        for(int m:lines)for(int t=m;t;t&=t-1){
            ++degree[low(t)];through[low(t)].push_back(m);
        }
    }
    template<class F> void match(int rest,Edges& selected,int limit,F& cb){
        if(!rest || (int)selected.size()==limit){cb(selected);return;}
        int i=low(rest);
        match(rest^(1<<i),selected,limit,cb);
        for(int m:through[i])if((rest&m)==m){
            selected.push_back(m);match(rest^m,selected,limit,cb);selected.pop_back();
        }
    }
    Edges extension(const Edges& selected){
        Edges z;
        for(int m:rich)if(find(selected.begin(),selected.end(),m)==selected.end())z.push_back(m);
        for(int m:selected)z.push_back(m|(1<<n));
        return z;
    }
};
bool melOK(const System& s){
    for(int u=1;u<=s.all;++u)if(pc(u)>=3){
        int sum=0;bool collinear=false;
        for(int m:s.lines){
            if((m&u)==u){collinear=true;break;}
            int d=pc(m&u);
            if(d>=2)sum+=3-d;
        }
        if(!collinear && sum<3)return false;
    }
    return true;
}
set<string> allowed[12];
void pointed(int n,const set<Edges>& objects,ofstream& out){
    int other=17-n, raw=0,mono=0, degpass=0;
    set<Edges> seen;
    for(const Edges& e:objects){
        System s(n,e);
        if(*max_element(s.degree.begin(),s.degree.begin()+n)>other-1)continue;
        ++degpass;
        if(!melOK(s))continue;
        ++mono;
        int needs=0;
        for(int i=0;i<n;++i)if(s.degree[i]>other-2)needs|=1<<i;
        Edges q;
        auto consume=[&](const Edges& sel){
            int used=0;string p,f;
            for(int m:sel){used|=m;p+=char(65+pc(m));}
            if(needs&~used)return;
            p+=string(n-pc(used),'B');
            for(int m:e)if(find(sel.begin(),sel.end(),m)==sel.end())f+=char(65+pc(m));
            sort(p.begin(),p.end());sort(f.begin(),f.end());
            if(!allowed[n].count(p+":"+f))return;
            ++raw;
            Edges z=canonical(n+1,s.extension(sel),true);
            if(seen.count(z))return;
            System marked(n+1,z);
            if(!melOK(marked))return;
            seen.insert(z);
        };
        s.match(s.all,q,n,consume);
    }
    for(const Edges& z:seen){
        out<<n;for(int m:z)out<<" "<<m;out<<"\n";
    }
    cout<<"wires "<<n<<" unmarked systems "<<objects.size()
        <<" degree pass "<<degpass<<" then monochrome Melchior "<<mono
        <<" candidate markings pre-isomorphism "<<raw
        <<" distinct marked systems passing all one-color restrictions "<<seen.size()<<endl;
}
int main(){
    ifstream in("wire18_allowed.txt");int h;string v;
    while(in>>h>>v)allowed[h].insert(v);
    ofstream out("wire18_pointed.txt");
    set<Edges> level;level.insert(Edges{});
    for(int n=2;n<=10;++n){
        if(n>=7)pointed(n,level,out);
        if(n==10)break;
        set<Edges> next;
        for(const Edges& e:level){
            System s(n,e);
            int limit=1+*min_element(s.heavy.begin(),s.heavy.begin()+n);
            Edges sel;
            auto consume=[&](const Edges& chosen){
                int k=chosen.size(), gained=0;
                for(int m:chosen)if(pc(m)==2)gained|=m;
                // Generate by deleting a point of minimum rich-line degree.
                for(int j=0;j<n;++j)if(s.heavy[j]+((gained>>j)&1)<k)return;
                next.insert(canonical(n+1,s.extension(chosen),false));
            };
            s.match(s.all,sel,limit,consume);
        }
        level.swap(next);
    }
}
'''
with open("wire18_gen.cpp", "w") as f:
    f.write(src)
subprocess.run(["c++", "-O3", "-std=c++17", "wire18_gen.cpp", "-o", "wire18_gen"], check=True)
subprocess.run(["./wire18_gen"], check=True, timeout=260)
```

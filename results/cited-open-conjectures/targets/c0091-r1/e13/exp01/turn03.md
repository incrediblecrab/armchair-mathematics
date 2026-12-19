```python
import pathlib, subprocess, time
w=next(pathlib.Path(".").glob("tutte17_*/search.py")).parent
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using A=array<int,12>;
inline int pc(int m){return __builtin_popcount(m);}
inline int lo(int m){return __builtin_ctz(m);}
struct Canon{
    const A &a; string best; int n;
    void rec(vector<int> p){
        bool changed;
        do {
            changed=false;
            for(int t=0;t<(int)p.size();++t){
                int s=p[t];vector<int> b;
                for(int c:p){
                    int q[4]={};
                    for(int z=c;z;z&=z-1){int i=lo(z);q[pc(s&a[i])]|=1<<i;}
                    for(int x:q)if(x)b.push_back(x);
                }
                if(b.size()!=p.size()){p.swap(b);changed=true;break;}
            }
        }while(changed);
        if((int)p.size()==n){
            string key;key.reserve(2*n);
            for(int i=0;i<n;++i){
                int m=0;for(int j=0;j<i;++j)if(a[lo(p[i])]&p[j])m|=1<<j;
                key.push_back(char(m>>8));key.push_back(char(m&255));
            }
            if(best.empty()||key<best)best=key;
            return;
        }
        int t=-1;
        for(int i=0;i<(int)p.size();++i)if(pc(p[i])>1 && (t<0||pc(p[i])<pc(p[t])))t=i;
        int seen=0,c=p[t];
        for(int z=c;z;z&=z-1){
            int i=lo(z);bool twin=false;
            for(int u=seen;u;u&=u-1){int j=lo(u);if(!((a[i]^a[j])&~((1<<i)|(1<<j)))){twin=true;break;}}
            if(twin)continue;
            seen|=1<<i;auto q=p;q[t]^=1<<i;q.insert(q.begin()+t,1<<i);rec(q);
        }
    }
    string key(){rec({(1<<n)-1});return best;}
};
A decode(const string&s){
    A a{};for(int i=0;i<int(s.size())/2;++i){
        int m=(uint8_t(s[2*i])<<8)+uint8_t(s[2*i+1]); a[i]|=m;
        for(int z=m;z;z&=z-1)a[lo(z)]|=1<<i;
    }return a;
}
bool pm(const A&a,int s){
    if(!s)return true;
    int i=lo(s);s^=1<<i;
    for(int z=a[i]&s;z;z&=z-1)if(pm(a,s^(z&-z)))return true;
    return false;
}
int main(int argc,char**argv){
    unordered_set<string> cur{""};
    for(int n=0;n<12;++n){
        unordered_set<string> next;
        for(const auto &s:cur){
            A a=decode(s);int masks[4]={};
            for(int i=0;i<n;++i)masks[pc(a[i])]|=1<<i;
            int avail=((1<<n)-1)^masks[3];
            // Add a minimum-degree vertex; isolated vertices correspond to m=0.
            for(int m=avail;;m=(m-1)&avail){
                int d=pc(m);bool ok=d<=3;
                for(int j=0;ok&&j<d;++j)if(masks[j]&&(j+1<d||(masks[j]&~m)))ok=false;
                if(ok){
                    for(int z=m;z;z&=z-1)a[lo(z)]|=1<<n;
                    a[n]=m;
                    next.insert(Canon{a,"",n+1}.key());
                    for(int z=m;z;z&=z-1)a[lo(z)]^=1<<n;
                }
                if(!m)break;
            }
        }
        cur.swap(next);cout<<"subcubic "<<n+1<<" "<<cur.size()<<endl;
    }
    map<string,int> types;vector<string> pass;
    for(auto &s:cur){
        auto a=decode(s);string deg;int deficit=0;
        for(int i=0;i<12;++i){int d=3-pc(a[i]);deficit+=d;if(d)deg+=char('0'+d);}
        if(deficit>10||pm(a,4095))continue;
        int rem=4095;bool ok=true;
        while(rem){
            int cc=rem&-rem,old=0;
            while(old!=cc){old=cc;for(int z=cc;z;z&=z-1)cc|=a[lo(z)];}
            rem^=cc;bool stub=false;for(int z=cc;z;z&=z-1)if(pc(a[lo(z)])<3)stub=true;
            if(!stub)ok=false;
        }
        if(ok){sort(deg.begin(),deg.end());++types[deg];pass.push_back(s);}
    }
    sort(pass.begin(),pass.end());ofstream f(argv[1]);
    for(auto&s:pass){auto a=decode(s);for(int m:a)f<<m<<" ";f<<"\n";}
    for(auto &[s,n]:types)cout<<"deficits "<<s<<" "<<n<<"\n";
    cout<<"eligible cores "<<pass.size()<<endl;
}
'''
(w/"cores.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-o",str(w/"cores"),str(w/"cores.cpp")],check=True)
t=time.monotonic()
subprocess.run([str((w/"cores").resolve()),str(w/"cores.txt")],check=True,timeout=240)
print("generation seconds",round(time.monotonic()-t,2))
```

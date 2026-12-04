```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

print("available generators:", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "labelg", "nauty-labelg", "g++", "clang++")}, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint32_t;
using G=array<M,25>;
int pop(M a){return __builtin_popcount(a);}
int ix(M a){return __builtin_ctz(a);}
M bit(int i){return M(1)<<i;}
using P=vector<M>;
string canon(const G&g,int n,P p){
    for(size_t j=0;j<p.size();){
        M s=p[j++]; P q; bool changed=false;
        for(M cell:p){
            if(!(cell&(cell-1))){q.push_back(cell);continue;}
            M buckets[25]={};
            for(M t=cell;t;t&=t-1)buckets[pop(g[ix(t)]&s)]|=t&-t;
            int k=0;
            for(M z:buckets)if(z){q.push_back(z);++k;}
            changed|=k>1;
        }
        if(changed){p.swap(q);j=0;}
    }
    int a=-1;
    for(int j=0;j<(int)p.size();++j)
        if(pop(p[j])>1&&(a<0||pop(p[j])<pop(p[a])))a=j;
    if(a<0){
        string key((n*(n-1)/2+7)/8,0);
        for(int i=1,k=0;i<n;++i)for(int j=0;j<i;++j,++k)
            if(g[ix(p[i])]&p[j])key[k>>3]|=1<<(k&7);
        return key;
    }
    string best; M seen=0;
    for(M t=p[a];t;t&=t-1){
        M b=t&-t;bool twin=false;
        for(M d=seen;d;d&=d-1)
            if(!((g[ix(b)]^g[ix(d)])&~(b|(d&-d)))){twin=true;break;}
        if(twin)continue;
        seen|=b;P q=p;q[a]^=b;q.insert(q.begin()+a,b);
        string s=canon(g,n,q);
        if(best.empty()||s<best)best=s;
    }
    return best;
}
G decode(const string&s,int n){
    G g={};
    for(int i=1,k=0;i<n;++i)for(int j=0;j<i;++j,++k)
        if((static_cast<unsigned char>(s[k>>3])>>(k&7))&1){
            g[i]|=bit(j);g[j]|=bit(i);
        }
    return g;
}
bool path(const G&g,int u,M blocked,int depth){
    M t=g[u]&~blocked;
    if(depth==5)return t!=0;
    for(;t;t&=t-1)if(path(g,ix(t),blocked|g[u]|bit(u),depth+1))return true;
    return false;
}
bool p6(const G&g,int n){
    for(int i=n-1;i>=0;--i)if(path(g,i,bit(i),1))return true;
    return false;
}
G add(G g,int n,M s){
    g[n]=s;
    for(M t=s;t;t&=t-1)g[ix(t)]|=bit(n);
    return g;
}
// A chordal residual outside a second guard's closed neighborhood is
// sufficient for a win with one remaining roamer (component by component).
bool chordal(const G&g,M t){
    while(t){
        M old=t;
        for(M z=t;z;z&=z-1){
            int i=ix(z);M a=g[i]&t;bool clique=true;
            for(M b=a;b;b&=b-1)if((a&~(b&-b))&~g[ix(b)]){clique=false;break;}
            if(clique)t^=bit(i);
        }
        if(old==t)return false;
    }
    return true;
}
bool evade(const G&g,int n,int h,int &depth,int &ci,int &cj){
    M all=bit(h)-1,nb[25],T[25][25],U[25][25],V[25][25];
    depth=0;ci=cj=-1;
    for(int i=0;i<n;++i)nb[i]=g[i]|bit(i);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        if(!(T[i][j]=all&~(nb[i]|nb[j]))){ci=i;cj=j;return false;}
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M u=0;
            for(M t=T[i][j];t;t&=t-1)u|=nb[ix(t)];
            U[i][j]=u&all;
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M v=all;
            for(M t=nb[i];t;t&=t-1)v&=U[ix(t)][j];
            V[i][j]=v;
        }
        ++depth;bool changed=false;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M u=T[i][j];
            for(M t=nb[j];t;t&=t-1)u&=V[i][ix(t)];
            if(!u){ci=i;cj=j;return false;}
            changed|=u!=T[i][j];T[i][j]=u;
        }
        if(!changed)return true;
    }
}
int main(){
    unordered_set<string> cur,nxt;cur.insert("");
    for(int n=1;n<=19&&!cur.empty();++n){
        long long hard=0,eligible[2]={},live[2]={};
        for(const string &key:cur){
            G g=decode(key,n);M all=bit(n)-1;int dep,i,j;
            bool maybe=n>=4;
            for(int u=0;u<n&&maybe;++u)maybe=!chordal(g,all&~(bit(u)|g[u]));
            if(maybe&&evade(g,n,n,dep,i,j)){
                ++hard;
                cout<<"H "<<n;for(int u=0;u<n;++u)cout<<" "<<g[u];cout<<endl;
                for(M s=1;s<=all;++s){
                    int dm=1+pop(s);
                    for(int u=0;u<n;++u)dm=max(dm,pop(g[u])+int((s>>u)&1));
                    if(dm>22-n)continue;
                    G b=add(add(g,n,s),n+1,bit(n));
                    if(p6(b,n+2))continue;
                    bool e=evade(b,n+2,n,dep,i,j);
                    for(int o=22;o<=23;++o)if(dm<=o-n-1){
                        ++eligible[o-22];live[o-22]+=e;
                    }
                    if(e)cout<<"LIVE "<<n<<" "<<s<<" "<<dm<<endl;
                }
            }
            if(n>=19)continue;
            M av=0;
            for(int j=0;j<n;++j)if(pop(g[j])<4)av|=bit(j);
            auto grow=[&](auto&&self,M s,M rem,int k)->void{
                if(s){
                    G b=add(g,n,s);
                    if(!p6(b,n+1))nxt.insert(canon(b,n+1,{bit(n+1)-1}));
                }
                if(k<4)while(rem){
                    M u=rem&-rem;rem^=u;self(self,s|u,rem,k+1);
                }
            };
            grow(grow,0,av,0);
        }
        cout<<"ROW "<<n<<" "<<cur.size()<<" "<<hard<<" "<<eligible[0]<<" "
            <<live[0]<<" "<<eligible[1]<<" "<<live[1]<<endl;
        cur.swap(nxt);nxt.clear();
    }
}
'''
atlas = Counter()
for H in nx.graph_atlas_g():
    if not H or not nx.is_connected(H) or max(dict(H.degree()).values()) > 4:
        continue
    def path(p):
        if len(p) == 6:
            return True
        return any(path(p + [v]) for v in H[p[-1]] if v not in p
                   and not any(H.has_edge(v,u) for u in p[:-1]))
    if not any(path([v]) for v in H):
        atlas[len(H)] += 1
with tempfile.TemporaryDirectory(prefix="quartic-",dir=".") as d:
    d = Path(d).resolve()
    (d/"q.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(d/"q.cpp"),"-o",str(d/"q")],check=True)
    try:
        r = subprocess.run([str(d/"q")],capture_output=True,timeout=265)
        out = r.stdout
        assert r.returncode==0,(r.returncode,r.stderr)
        status = "complete"
    except subprocess.TimeoutExpired as e:
        out = e.stdout or b""
        status = "time cap; only completed ROWs are exhaustive"
    print("ROW = residual order, connected iso classes, internally hard, "
          "eligible/live single traces at 22, eligible/live at 23")
    for line in out.decode().splitlines():
        print(line)
        if line.startswith("ROW "):
            _,n,c,*_ = line.split()
            if int(n)<=7: assert int(c)==atlas[int(n)]
    print(status)
```

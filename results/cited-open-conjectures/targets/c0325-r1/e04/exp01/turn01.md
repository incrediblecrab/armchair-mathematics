```python
from pathlib import Path
import subprocess, tempfile, os
from collections import Counter
from itertools import combinations

work = Path("nice17_exact")
work.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
using P=vector<V>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
int rel(int x,const V& ord){
    int y=0; for(int i=0;i<(int)ord.size();++i) if(x&(1<<ord[i])) y|=1<<i;
    return y;
}
V canon(const V& L,P cells,const vector<int>& twins){
    for(;;){
        P q; vector<uint64_t> ty;
        for(int e:L){
            uint64_t z=0;
            for(const V& c:cells){int k=0;for(int u:c) k+=!!(e&(1<<u));z=(z<<4)|k;}
            ty.push_back(z);
        }
        for(const V& c:cells){
            if(c.size()==1){q.push_back(c);continue;}
            map<vector<uint64_t>,V> groups;
            for(int u:c){
                vector<uint64_t> sig;
                for(int j=0;j<(int)L.size();++j)if(L[j]&(1<<u))sig.push_back(ty[j]);
                sort(sig.begin(),sig.end());groups[sig].push_back(u);
            }
            for(auto& g:groups)q.push_back(g.second);
        }
        if(q.size()==cells.size())break;
        cells.swap(q);
    }
    int t=-1;
    for(int j=0;j<(int)cells.size();++j){
        auto &c=cells[j]; int mask=0; for(int u:c)mask|=1<<u;
        if(mask&~twins[c[0]]){
            if(t<0||c.size()<cells[t].size())t=j;
        }
    }
    if(t<0){
        V ord,res;for(auto&c:cells)ord.insert(ord.end(),c.begin(),c.end());
        for(int e:L)res.push_back(rel(e,ord));
        sort(res.begin(),res.end());return res;
    }
    int used=0;V best;bool first=true;
    for(int u:cells[t]){
        if(used&(1<<u))continue;
        used|=twins[u];P p=cells;
        p[t].erase(find(p[t].begin(),p[t].end(),u));p.insert(p.begin()+t,V{u});
        V r=canon(L,p,twins);
        if(first||r<best){best=r;first=false;}
    }
    return best;
}
V key(V L,int n,bool marked){
    sort(L.begin(),L.end()); P p(1);V twins(n);
    for(int u=0;u<n;++u){
        if(!marked||u<n-1)p[0].push_back(u);else p.push_back(V{u});
        twins[u]|=1<<u;
        for(int v=0;v<u;++v){
            int d=(1<<u)|(1<<v);bool ok=true;
            for(int e:L)if(pc(e&d)==1&&!binary_search(L.begin(),L.end(),e^d)){ok=false;break;}
            if(ok){twins[u]|=1<<v;twins[v]|=1<<u;}
        }
    }
    return canon(L,p,twins);
}
V lines(const V& L,int n){
    V res=L;for(int i=0;i<n;++i)for(int j=0;j<i;++j){
        int pair=(1<<i)|(1<<j);bool covered=false;
        for(int e:L)if((e&pair)==pair){covered=true;break;}
        if(!covered)res.push_back(pair);
    }
    return res;
}
void ext(const V& fl,int i,int used,int n,bool marked,V& tmp,set<V>& out){
    V rich;for(int e:tmp)if(pc(e)>=3)rich.push_back(e);
    out.insert(key(rich,n+1,marked));
    for(int j=i;j<(int)fl.size();++j)if(!(used&fl[j])){
        tmp[j]|=1<<n;
        ext(fl,j+1,used|fl[j],n,marked,tmp,out);
        tmp[j]^=1<<n;
    }
}
set<V> extend(const set<V>& db,int n,bool marked){
    set<V> out;for(auto& L:db){auto fl=lines(L,n),tmp=fl;ext(fl,0,0,n,marked,tmp,out);}
    return out;
}
bool mel(const V& fl,int n){
    for(int s=7;s<(1<<n);++s){
        int m=pc(s);if(m<3)continue;
        int surplus=0;bool rank2=false;
        for(int e:fl){int k=pc(s&e);if(k==m){rank2=true;break;}if(k>=2)surplus+=3-k;}
        if(!rank2&&surplus<3)return false;
    }
    return true;
}
int main(){
    set<V> db{V{}};
    for(int n=2;n<=9;++n){
        if(n>=7){
            auto marked=extend(db,n,true);ofstream o("skeleton"+to_string(n)+".txt");
            int pass=0;
            for(auto& L:marked){
                V fl=lines(L,n+1);
                if(!mel(fl,n+1))continue;
                ++pass;o<<L.size();for(int e:L)o<<" "<<e;o<<"\n";
            }
            cout<<"color "<<n<<" unmarked "<<db.size()<<" marked "<<marked.size()<<" restriction-Melchior "<<pass<<endl;
        }
        if(n<9)db=extend(db,n,false);
    }
}
'''
(work/"skeleton.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","skeleton.cpp","-o","skeleton"],cwd=work,check=True)
subprocess.run(["./skeleton"],cwd=work,check=True)

def profiles(n, opposite):
    out=Counter()
    for row in (work/f"skeleton{n}.txt").read_text().splitlines():
        _, *ll = map(int,row.split())
        p=1<<n
        big=[e for e in ll if not e&p]
        small=[]
        for i,j in combinations(range(n),2):
            q=(1<<i)|(1<<j)
            if all(e&q!=q for e in ll): small.append(q)
        sec=big+small
        if len(sec)<opposite: continue
        deg=[sum(e>>i&1 for e in sec) for i in range(n)]
        if max(deg)>opposite-2: continue
        out[sum(deg)]+=1
    return out
for a,b in [(7,9),(8,8)]:
    A,B=profiles(a,b),profiles(b,a)
    total=sum(x*y for k,x in A.items() for l,y in B.items() if k+l<=a*b)
    print("sizes",(a,b),"individually eligible skeletons",sum(A.values()),sum(B.values()),
          "ordered skeleton pairs within mixed-pair budget",total,flush=True)
```

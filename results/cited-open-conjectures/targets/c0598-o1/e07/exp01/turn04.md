```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import subprocess, tempfile, shutil
from pathlib import Path

def types(m):
    F=(1<<m)-1
    I=[x for x in range(F+1) if not x&(((x<<1)&F)|(x>>(m-1)))]
    sides=[s for s in combinations_with_replacement(I,3)
           if s[0]|s[1]|s[2]==F and not s[0]&s[1]&s[2]]
    @lru_cache(None)
    def parts(x):
        if not x: return [()]
        return [(z,)+t for z in I if z&(x&-x) and z&x==z for t in parts(x^z)]
    P=[1<<i|1<<j for i,j in combinations(range(m),2) if 1<j-i<m-1]
    maps=[[sum(1<<((d*i+s)%m) for i in range(m) if x>>i&1) for x in range(F+1)]
          for d in (-1,1) for s in range(m)]
    seen=set()
    for a,b in combinations_with_replacement(sides,2):
        ab=a+b
        ds=[sum(x>>i&1 for x in ab) for i in range(m)]
        if max(ds)>3: continue
        for w in parts(sum(1<<i for i,d in enumerate(ds) if d==2)):
            key=a,b,tuple(sorted(w))
            if key in seen: continue
            c=ab+w
            if not all(any(x&p==p for x in c) for p in P): continue
            ring=lambda cols:tuple(sum(1<<j for j,x in enumerate(cols) if x>>i&1)
                                    for i in range(m))
            if len(set(ring(c)))!=m: continue
            orb=[]
            for f in maps:
                u,v=sorted(tuple(sorted(f[x] for x in side)) for side in (a,b))
                orb.append((u,v,tuple(sorted(f[x] for x in w))))
            seen.update(orb)
            u,v,z=min(orb)
            yield (7,56)+ring(u+v+z)

T=[s for m in (4,5,6) for s in sorted(types(m))]
assert len(T)==102
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned long long;
int len(int x){return 32-__builtin_clz(x);}
using V=vector<int>;
using Key=tuple<int,V,V,V>;
Key canon(int a,int b,const V &ring){
    int m=ring.size(), used=a|b;
    for(int x:ring)used|=x;
    Key best; bool init=false;
    for(int d:{-1,1})for(int s=0;s<m;s++){
        V u,v,w;
        for(int z=used;z;z&=z-1){
            int bit=z&-z, col=0;
            for(int i=0;i<m;i++)if(ring[i]&bit)col|=1<<((m+s+d*i)%m);
            ((bit&a)?u:(bit&b)?v:w).push_back(col);
        }
        sort(u.begin(),u.end());sort(v.begin(),v.end());sort(w.begin(),w.end());
        if(u>v)swap(u,v);
        Key k={m,u,v,w};if(!init||k<best)best=k,init=true;
    }
    return best;
}
vector<V> T;
map<Key,int> ids;
V live;
int G[16];
bool path(int v,int allow,int dep){
    int c=G[v]&allow;
    if(dep==5)return c;
    while(c){int z=c&-c;c-=z;if(path(__builtin_ctz(z),allow&~G[v],dep+1))return true;}
    return false;
}
bool p6(int n){
    for(int v=0;v<n;v++)if(path(v,((1<<n)-1)^(1<<v),1))return true;
    return false;
}
struct Search{
    V s,ring,pool,ord,inc;
    int a,b,q,m,lim,ans=-1;
    array<unordered_map<U,bool>,7> memo;
    Search(V s,int i,int j):s(s),a(s[i]),b(s[j]){
        int used=0;for(int x:s)used|=x;q=len(used);assert(used+1==1<<q);
    }
    bool safe(U key){
        int d=ring.size(), n=s.size();
        auto it=memo[d].find(key);if(it!=memo[d].end())return it->second;
        // A coincident old/new triple is a false twin in this expanded
        // graph. An induced P6 cannot use both false twins.
        V all=s;all.insert(all.end(),ring.begin(),ring.end());
        fill(G,G+all.size(),0);
        for(int i=0;i<(int)all.size();i++)for(int j=0;j<i;j++)
            if(!(all[i]&all[j]))G[i]|=1<<j,G[j]|=1<<i;
        bool ok=!p6(all.size());
        memo[d].emplace(key,ok);return ok;
    }
    bool dfs(int depth,int fresh,U key,int first,int second){
        for(int i=0;i<(int)pool.size();i++){
            int v=pool[i];
            if(len(v)>q+fresh+1)continue;
            if(depth && ord[i]<first)continue;
            if(depth==m-1 && ord[i]<second)continue;
            bool ok=true;
            for(int j=0;j<depth;j++){
                bool edge=(j==depth-1 || (j==0 && depth==m-1));
                if(v==ring[j] || edge!=!(v&ring[j])){ok=false;break;}
            }
            if(!ok)continue;
            U k=(key<<s.size())|inc[i];
            ring.push_back(v);
            if(safe(k)){
                if(depth==m-1){
                    int t=ids.at(canon(a,b,ring));
                    if(live[t]){ans=t;return true;}
                }else if(dfs(depth+1,max(fresh,len(v)-q),k,
                             depth?first:ord[i],depth==1?ord[i]:second))return true;
            }
            ring.pop_back();
        }
        return false;
    }
    bool run(int length,int limit){
        m=length;lim=limit;
        for(auto &c:memo)c.clear();
        pool.clear();ord.clear();inc.clear();ring.clear();
        for(int i=0;i<q+lim;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
            int v=(1<<i)|(1<<j)|(1<<k);
            if((a&v)&&(b&v))pool.push_back(v);
        }
        stable_sort(pool.begin(),pool.end(),[&](int x,int y){
            return (find(s.begin(),s.end(),x)!=s.end())>(find(s.begin(),s.end(),y)!=s.end());
        });
        for(int v:pool){
            ord.push_back((v&((1<<q)-1))|((v>>q)?(1<<q):0));
            int c=0;for(int j=0;j<(int)s.size();j++)if(!(v&s[j]))c|=1<<j;
            inc.push_back(c);
        }
        return dfs(0,0,0,0,0);
    }
};
int main(){
    int n;cin>>n;T.resize(n);live.assign(n,1);
    for(int h=0;h<n;h++){
        int k;cin>>k;T[h].resize(k);for(int &x:T[h])cin>>x;
        auto id=canon(7,56,V(T[h].begin()+2,T[h].end()));
        assert(ids.emplace(id,h).second);
    }
    map<tuple<int,int,int>,int> cert;
    for(int rd=1;;rd++){
        V del;map<int,int> targets,usedlabels;int supports=0;
        for(int h=0;h<n;h++)if(live[h]){
            auto &s=T[h];bool ok=true;
            for(int i=0;ok&&i<(int)s.size();i++)for(int j=i+1;j<(int)s.size();j++){
                if(s[i]&s[j])continue;
                auto edge=make_tuple(h,i,j);
                if(i==0 && j==1)cert[edge]=h;
                if(!cert.count(edge)||!live[cert[edge]]){
                    Search f(s,i,j);bool found=false;
                    // Smaller alphabets first; the last pass covers every
                    // partial injection into old labels, plus canonical fresh labels.
                    for(int cap:{0,1,6}){
                        for(int m:{4,5,6})if(f.run(m,min(cap,m))){found=true;break;}
                        if(found)break;
                    }
                    if(!found){ok=false;break;}
                    cert[edge]=f.ans;
                    int u=0;for(int x:s)u|=x;for(int x:f.ring)u|=x;
                    usedlabels[__builtin_popcount(u)]++;
                }
                targets[T[cert[edge]].size()-2]++;supports++;
            }
            if(!ok)del.push_back(h);
        }
        cout<<"round "<<rd<<": "<<count(live.begin(),live.end(),1)<<" live, "
            <<del.size()<<" removed, "<<supports<<" supported edges; target lengths";
        for(auto [m,c]:targets)cout<<" "<<m<<":"<<c;
        cout<<"; new nonroot witnesses by union support";
        for(auto [m,c]:usedlabels)cout<<" "<<m<<":"<<c;
        cout<<endl;
        if(del.empty())break;for(int h:del)live[h]=0;
    }
    cout<<"ten-label live IDs:";
    for(int h=0;h<n;h++)if(live[h]&&len(*max_element(T[h].begin(),T[h].end()))<=10)cout<<" "<<h;
    cout<<endl;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler"
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/"glue.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run([cc,"-std=c++17","-O3",str(p),"-o",exe],check=True)
    data=str(len(T))+"\n"+"\n".join(" ".join(map(str,(len(s),*s))) for s in T)
    subprocess.run([exe],input=data,text=True,check=True)
```

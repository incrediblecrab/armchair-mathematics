```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt, lcm
import subprocess
import networkx as nx

# Run the whole enumeration in this invocation; no cross-run files are needed.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using K=vector<int>;
const int B=3;
int U(int e){return e>>16;}
int V(int e){return (e>>4)&4095;}
int L(int e){return e&15;}
int ed(int u,int v,int l){
    assert(min(u,v)>=0 && max(u,v)<4096 && l>0 && l<16);
    return (min(u,v)<<16)|(max(u,v)<<4)|l;
}
int order(const K& a){int h=0;for(int e:a)h=max(h,V(e)+1);return h;}
K deg(const K& a){K d(order(a));for(int e:a){++d[U(e)];++d[V(e)];}return d;}
using Adj=vector<vector<pair<int,int>>>;
K refine(const K& a,const Adj& adj,K c){
    int h=c.size();
    while(true){
        vector<K> s(h);
        for(int i=0;i<h;i++){
            s[i].push_back(c[i]);
            for(auto [j,l]:adj[i])s[i].push_back((l<<16)|c[j]);
            sort(s[i].begin()+1,s[i].end());
        }
        K o(h),z(h);iota(o.begin(),o.end(),0);
        sort(o.begin(),o.end(),[&](int i,int j){return s[i]<s[j];});
        int t=0;
        for(int k=0;k<h;k++){
            if(k && s[o[k]]!=s[o[k-1]])++t;
            z[o[k]]=t;
        }
        bool stable=set<int>(c.begin(),c.end()).size()==size_t(t+1);
        c.swap(z);
        if(t+1==h){
            K r;for(int e:a)r.push_back(ed(c[U(e)],c[V(e)],L(e)));
            sort(r.begin(),r.end());return r;
        }
        if(stable){
            vector<K> g(t+1);
            for(int i=0;i<h;i++)g[c[i]].push_back(i);
            int k=-1;
            for(int j=0;j<=t;j++)
                if(g[j].size()>1 && (k<0 || g[j].size()<g[k].size()))k=j;
            K best;
            for(int i:g[k]){
                K z=c;z[i]=t+1;
                K r=refine(a,adj,z);
                if(best.empty() || r<best)best.swap(r);
            }
            return best;
        }
    }
}
K canon(const K& a){
    K d=deg(a);Adj adj(d.size());
    for(int e:a){
        adj[U(e)].push_back({V(e),L(e)});
        adj[V(e)].push_back({U(e),L(e)});
    }
    return refine(a,adj,d);
}
int bfs(const K& a){
    int h=order(a),n=h;for(int e:a)n+=L(e)-1;
    int r=n;
    if(n<=64){
        uint64_t A[64]={},all=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
        auto link=[&](int u,int v){A[u]|=uint64_t(1)<<v;A[v]|=uint64_t(1)<<u;};
        for(int e:a){
            int u=U(e);
            for(int j=1;j<L(e);j++){link(u,h);u=h++;}
            link(u,V(e));
        }
        for(int i=0;i<n;i++){
            uint64_t f=uint64_t(1)<<i,seen=f;int t=0;
            while(seen!=all && t<r){
                uint64_t z=0;
                for(uint64_t s=f;s;s&=s-1)z|=A[__builtin_ctzll(s)];
                f=z&~seen;seen|=z;++t;
            }
            r=min(r,t);if(n-2*r>B)return B+1;
        }
    }else{
        vector<K>A(n);
        auto link=[&](int u,int v){A[u].push_back(v);A[v].push_back(u);};
        for(int e:a){
            int u=U(e);for(int j=1;j<L(e);j++){link(u,h);u=h++;}
            link(u,V(e));
        }
        for(int i=0;i<n;i++){
            K d(n,-1),q={i};d[i]=0;
            for(size_t j=0;j<q.size();j++)for(int x:A[q[j]])if(d[x]<0){
                d[x]=1+d[q[j]];q.push_back(x);
            }
            assert(int(q.size())==n);r=min(r,d[q.back()]);
            if(n-2*r>B)return B+1;
        }
    }
    return n-2*r;
}
map<K,int> level;
void insert(K a,bool suppress){
    if(suppress){
        K d=deg(a);
        for(int i=0;i<int(d.size());i++)if(d[i]==2){
            int p=-1,q=-1;
            for(int j=0;j<int(a.size());j++)if(U(a[j])==i || V(a[j])==i){
                if(p<0)p=j;else q=j;
            }
            if(q<0)return; // all-degree-two cycle
            int e=a[p],f=a[q];
            a[p]=ed(U(e)+V(e)-i,U(f)+V(f)-i,L(e)+L(f));
            a.erase(a.begin()+q);
        }
        K id(d.size(),-1);int h=0;
        for(int i=0;i<int(d.size());i++)if(d[i]!=2)id[i]=h++;
        for(int& e:a)e=ed(id[U(e)],id[V(e)],L(e));
    }
    for(int e:a)if(U(e)==V(e)?(L(e)<3 || L(e)>4):L(e)>3)return;
    sort(a.begin(),a.end());
    for(int i=1;i<int(a.size());i++)if(a[i]==a[i-1] && L(a[i])==1)return;
    if(level.count(a))return;
    int b=bfs(a);
    if(b<=B)level.emplace(canon(a),b);
}
vector<K> cuts[5][3];
void children(const K& a){
    K d=deg(a),pos;int h=d.size(),m=a.size();
    for(int i=0;i<h;i++)if(d[i]<B+2)pos.push_back(i);
    for(int j=0;j<m;j++)pos.push_back(h+j);
    for(int i=0;i<int(pos.size());i++)for(int j=i;j<int(pos.size());j++){
        int x=pos[i],y=pos[j];
        if(x==y && x<h)continue;
        bool sup=(x<h && d[x]==1)||(y<h && d[y]==1);
        if(y<h){
            int e=ed(x,y,1);
            if(binary_search(a.begin(),a.end(),e))continue;
            K base=a;base.push_back(e);insert(base,sup);continue;
        }
        int f=y-h;
        if(x<h){
            int e=a[f];K base=a;base.push_back(ed(x,h,1));
            for(const K& p:cuts[L(e)][1]){
                base[f]=ed(U(e),h,p[0]);base.push_back(ed(h,V(e),p[1]));
                insert(base,sup);base.pop_back();
            }
        }else if(x==y){
            int e=a[f];K base=a;base.push_back(ed(h,h+1,1));
            for(const K& p:cuts[L(e)][2]){
                if(p[1]==1)continue;
                base[f]=ed(U(e),h,p[0]);base.push_back(ed(h,h+1,p[1]));
                base.push_back(ed(h+1,V(e),p[2]));
                insert(base,false);base.resize(m+1);
            }
        }else{
            int g=x-h,e=a[g],k=a[f];K base=a;base.push_back(ed(h,h+1,1));
            for(const K& p:cuts[L(e)][1])for(const K& s:cuts[L(k)][1]){
                base[g]=ed(U(e),h,p[0]);base[f]=ed(U(k),h+1,s[0]);
                base.push_back(ed(h,V(e),p[1]));base.push_back(ed(h+1,V(k),s[1]));
                insert(base,false);base.resize(m+1);
            }
        }
    }
}
int main(){
    for(int l=2;l<=4;l++)for(int i=1;i<=3;i++)for(int j=1;j<=3;j++){
        if(i+j>=l && (i+j-l)%2==0)cuts[l][1].push_back({i,j});
        for(int k=1;k<=3;k++)
            if(i+j+k>=l && (i+j+k-l)%2==0)cuts[l][2].push_back({i,j,k});
    }
    ifstream seed("seed");int m;
    while(seed>>m){
        K a;for(int j=0,u,v,l;j<m;j++){seed>>u>>v>>l;a.push_back(ed(u,v,l));}
        insert(a,false);
    }
    assert(!level.empty());
    ofstream out("records");
    for(int q=0;;q++){
        map<int,int> ct;
        for(const auto& [a,b]:level){
            ct[b]++;
            if(q){out<<q<<" "<<b;for(int e:a)out<<" "<<e;out<<"\n";}
        }
        out.flush();
        cout<<"rank "<<q<<" counts";
        for(auto [b,n]:ct)cout<<" b"<<b<<":"<<n;
        cout<<endl;
        if(q>=2 && level.empty())break;
        map<K,int> old;old.swap(level);
        if(q==1)for(int x=2;x<=3;x++)for(int y=x;y<=3;y++)
            insert({ed(0,1,1),ed(0,1,x),ed(0,1,y)},false);
        for(const auto& [a,b]:old)children(a);
    }
}
'''
with TemporaryDirectory(prefix="randic_") as tmp:
    w = Path(tmp)
    (w/"enum.cpp").write_text(src)
    subprocess.run(["g++", "-O3", "-std=c++17", "enum.cpp", "-o", "enum"], cwd=w, check=True)
    with (w/"seed").open("w") as out:
        for h in range(2, 9):
            for T in nx.nonisomorphic_trees(h):
                ds = [d for _, d in T.degree()]
                if 2 in ds or max(ds)>5 or ds.count(1)>5:
                    continue
                E = list(T.edges())
                for lens in product((1,2,3), repeat=len(E)):
                    print(len(E), *(a for (u,v),l in zip(E,lens) for a in (u,v,l)), file=out)
    try:
        subprocess.run(["./enum"], cwd=w, check=True, timeout=246)
        print("all ranks completed", flush=True)
    except subprocess.TimeoutExpired:
        print("partial enumeration: only the printed ranks are complete", flush=True)

    Q = 10**10
    @lru_cache(None)
    def weight(p):
        s = max(k for k in range(1,isqrt(p)+1) if p%(k*k)==0)
        f = p//(s*s)
        assert 60%(s*f)==0
        return f, 60//(s*f)
    @lru_cache(None)
    def interval(form):
        low = high = 0
        for f,c in form:
            z = isqrt(f*Q*Q)
            lo,hi = z,z+(z*z!=f*Q*Q)
            low += min(lo*c,hi*c)
            high += max(lo*c,hi*c)
        return low,high
    counts, small = Counter(), Counter()
    best = {}
    pending = defaultdict(dict)
    with (w/"records").open() as records:
        for line in records:
            rank,b,*packed=map(int,line.split())
            E=[(e>>16,(e>>4)&4095,e&15) for e in packed]
            h=1+max(v for u,v,l in E)
            n=h+sum(l-1 for u,v,l in E)
            r=(n-b)//2
            assert 2*r+b==n and len(E)-h+1==rank
            d=Counter(x for u,v,l in E for x in (u,v))
            P=Counter()
            for u,v,l in E:
                if l==1:
                    P[d[u]*d[v]]+=1
                else:
                    P[2*d[u]]+=1
                    P[2*d[v]]+=1
                    P[4]+=l-2
            c=Counter({1:-60*r})
            for p,k in P.items():
                f,t=weight(p)
                c[f]+=k*t
            form=tuple(sorted((f,v) for f,v in c.items() if v))
            lo,hi=interval(form)
            assert lo>=0, ("possible counterexample",E,b,r,P,form)
            if lo<=best.get(b,10**40):
                best[b]=min(hi,best.get(b,10**40))
                pending[b][form]=(lo,hi,r,sorted((p,k) for p,k in P.items() if k),E)
            counts[b]+=1
            if n<=7:small[b]+=1
    print("counts by b",sorted(counts.items()),"normalized order <=7",sorted(small.items()))
    for b in sorted(best):
        contenders=[(form,data[2:]) for form,data in pending[b].items() if data[0]<=best[b]]
        print("b",b,"minimum contenders: (coefficients of 60*gap, (radius, products, kernel))",
              contenders)
```

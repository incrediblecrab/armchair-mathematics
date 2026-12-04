```python
from pathlib import Path
from itertools import product
import subprocess
import networkx as nx

w = Path("/tmp/randic_chain_o6gy1yaf")
assert (w / "kern.py").is_file()
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using K=vector<int>;
int U(int e){return e>>16;}
int V(int e){return (e>>4)&4095;}
int L(int e){return e&15;}
int edge(int u,int v,int l){
    assert(u>=0 && v>=0 && max(u,v)<4096 && l>0 && l<16);
    return (min(u,v)<<16)|(max(u,v)<<4)|l;
}
int order(const K& a){int h=0; for(int e:a) h=max(h,V(e)+1); return h;}
K deg(const K& a){
    K d(order(a)); for(int e:a){++d[U(e)];++d[V(e)];} return d;
}
int B;
using Adj=vector<vector<pair<int,int>>>;
K refine(const K& a,const Adj& adj,K c){
    int h=c.size();
    while(true){
        vector<K> s(h);
        for(int i=0;i<h;i++){
            s[i].push_back(c[i]);
            for(auto [j,l]:adj[i]) s[i].push_back((l<<16)|c[j]);
            sort(s[i].begin()+1,s[i].end());
        }
        K o(h),z(h); iota(o.begin(),o.end(),0);
        sort(o.begin(),o.end(),[&](int i,int j){return s[i]<s[j];});
        int t=0;
        for(int k=0;k<h;k++){
            if(k && s[o[k]]!=s[o[k-1]]) ++t;
            z[o[k]]=t;
        }
        bool stable=(set<int>(c.begin(),c.end()).size()==size_t(t+1));
        c.swap(z);
        if(t+1==h){
            K r; for(int e:a) r.push_back(edge(c[U(e)],c[V(e)],L(e)));
            sort(r.begin(),r.end()); return r;
        }
        if(stable){
            vector<K> g(t+1);
            for(int i=0;i<h;i++) g[c[i]].push_back(i);
            int k=-1;
            for(int j=0;j<=t;j++)
                if(g[j].size()>1 && (k<0 || g[j].size()<g[k].size())) k=j;
            K best;
            for(int i:g[k]){
                K z=c; z[i]=t+1;
                K r=refine(a,adj,z);
                if(best.empty() || r<best) best.swap(r);
            }
            return best;
        }
    }
}
K canon(const K& a){
    K d=deg(a); Adj adj(d.size());
    for(int e:a){
        adj[U(e)].push_back({V(e),L(e)});
        adj[V(e)].push_back({U(e),L(e)});
    }
    return refine(a,adj,d);
}
K suppress(K a){
    K d=deg(a);
    for(int i=0;i<int(d.size());i++) if(d[i]==2){
        int p=-1,q=-1;
        for(int k=0;k<int(a.size());k++) if(U(a[k])==i || V(a[k])==i){
            if(p<0)p=k; else q=k;
        }
        if(q<0) return {};
        int e=a[p],f=a[q];
        a[p]=edge(U(e)+V(e)-i,U(f)+V(f)-i,L(e)+L(f));
        a.erase(a.begin()+q);
    }
    K ids(d.size(),-1); int t=0;
    for(int i=0;i<int(d.size());i++) if(d[i]!=2) ids[i]=t++;
    for(int& e:a){
        int u=U(e),v=V(e),l=L(e);
        if(u==v ? (l<3 || l>4) : l>3) return {};
        e=edge(ids[u],ids[v],l);
    }
    sort(a.begin(),a.end());
    for(int j=1;j<int(a.size());j++) if(a[j]==a[j-1] && L(a[j])==1)return {};
    return a;
}
int bfs(const K& a){
    int h=order(a),n=h; for(int e:a)n+=L(e)-1;
    int r=n;
    if(n<=64){
        uint64_t A[64]={}, all=(n==64 ? ~uint64_t(0) : (uint64_t(1)<<n)-1);
        auto link=[&](int u,int v){
            A[u]|=uint64_t(1)<<v; A[v]|=uint64_t(1)<<u;
        };
        for(int e:a){
            int u=U(e);
            for(int j=1;j<L(e);j++){link(u,h);u=h++;}
            link(u,V(e));
        }
        for(int i=0;i<n;i++){
            uint64_t f=uint64_t(1)<<i,seen=f; int t=0;
            while(seen!=all && t<r){
                uint64_t z=0;
                for(uint64_t s=f;s;s&=s-1) z|=A[__builtin_ctzll(s)];
                f=z&~seen; seen|=z; ++t;
            }
            r=min(r,t); if(n-2*r>B)return B+1;
        }
    }else{
        vector<K> A(n);
        auto link=[&](int u,int v){A[u].push_back(v);A[v].push_back(u);};
        for(int e:a){
            int u=U(e);
            for(int j=1;j<L(e);j++){link(u,h);u=h++;}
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
map<K,int> nextlev;
void insert(const K& a){
    if(a.empty())return;
    if(nextlev.count(a))return;
    int b=bfs(a);
    if(b<=B)nextlev.emplace(canon(a),b);
}
vector<K> cuts[5][3];
void children(const K& a){
    K d=deg(a),pos;int h=d.size(),m=a.size();
    for(int i=0;i<h;i++)if(d[i]<B+2)pos.push_back(i);
    for(int j=0;j<m;j++)pos.push_back(h+j);
    for(int i=0;i<int(pos.size());i++)for(int j=i;j<int(pos.size());j++){
        int x=pos[i],y=pos[j];
        if(x==y && x<h)continue;
        if(y<h){
            int e=edge(x,y,1);
            if(binary_search(a.begin(),a.end(),e))continue;
            K base=a;base.push_back(e);insert(suppress(base));continue;
        }
        int f=y-h;
        if(x<h){
            K base=a;int e=a[f];base.push_back(edge(x,h,1));
            for(const K& p:cuts[L(e)][1]){
                base[f]=edge(U(e),h,p[0]);base.push_back(edge(h,V(e),p[1]));
                insert(suppress(base));base.pop_back();
            }
        }else if(x==y){
            int e=a[f]; K base=a;base.push_back(edge(h,h+1,1));
            for(const K& p:cuts[L(e)][2]){
                if(p[1]==1)continue;
                base[f]=edge(U(e),h,p[0]);base.push_back(edge(h,h+1,p[1]));
                base.push_back(edge(h+1,V(e),p[2]));
                insert(suppress(base));base.resize(m+1);
            }
        }else{
            int g=x-h,e=a[g],k=a[f];K base=a;base.push_back(edge(h,h+1,1));
            for(const K& p:cuts[L(e)][1])for(const K& s:cuts[L(k)][1]){
                base[g]=edge(U(e),h,p[0]);base[f]=edge(U(k),h+1,s[0]);
                base.push_back(edge(h,V(e),p[1]));base.push_back(edge(h+1,V(k),s[1]));
                insert(suppress(base));base.resize(m+1);
            }
        }
    }
}
string name(int q){return "enum"+to_string(B)+"_"+to_string(q)+".txt";}
void save(int q){
    ofstream out(name(q));map<int,int> ct;
    for(auto& [a,b]:nextlev){
        out<<b<<" "<<a.size();for(int e:a)out<<" "<<e;out<<"\n";ct[b]++;
    }
    cout<<"B="<<B<<" rank="<<q<<" counts";
    for(auto [b,n]:ct)cout<<" "<<b<<":"<<n;
    cout<<endl;
}
int main(int argc,char** argv){
    B=stoi(argv[1]);int start=stoi(argv[2]);
    for(int l=2;l<=4;l++)for(int i=1;i<=3;i++)for(int j=1;j<=3;j++){
        if(i+j>=l && (i+j-l)%2==0)cuts[l][1].push_back({i,j});
        for(int k=1;k<=3;k++)
            if(i+j+k>=l && (i+j+k-l)%2==0)cuts[l][2].push_back({i,j,k});
    }
    if(start==0){
        ifstream seed("seed"+to_string(B));int m;
        while(seed>>m){
            K a;for(int j=0,u,v,l;j<m;j++){seed>>u>>v>>l;a.push_back(edge(u,v,l));}
            sort(a.begin(),a.end());insert(a);
        }
        assert(!nextlev.empty());save(0);nextlev.clear();
    }
    for(int q=start;;q++){
        ifstream in(name(q));assert(in);nextlev.clear();
        if(q==1)for(int x=2;x<=3;x++)for(int y=x;y<=3;y++)
            insert({edge(0,1,1),edge(0,1,x),edge(0,1,y)});
        int b,m;
        while(in>>b>>m){K a(m);for(int& e:a)in>>e;children(a);}
        save(q+1);
        if(q>=1 && nextlev.empty())break;
    }
}
'''
(w/"enum.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","enum.cpp","-o","enum"],cwd=w,check=True)
for B in (1,2,3):
    with (w/f"seed{B}").open("w") as f:
        D=B+2
        for h in range(2,2*D-1):
            for T in nx.nonisomorphic_trees(h):
                d=dict(T.degree())
                if 2 in d.values() or max(d.values())>D or sum(v==1 for v in d.values())>D:
                    continue
                edges=list(T.edges())
                for p in product(range(1,4),repeat=h-1):
                    print(h-1,*(v for (u,z),l in zip(edges,p) for v in (u,z,l)),file=f)
    try:
        subprocess.run(["./enum",str(B),"0"],cwd=w,check=True,timeout=245 if B==3 else 15)
    except subprocess.TimeoutExpired:
        print("Time slice ended; all completed ranks are saved.",flush=True)
        break
```

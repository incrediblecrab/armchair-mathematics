```python
import base64, itertools as it, pathlib, struct, subprocess, tempfile, time, zlib
from collections import Counter
import networkx as nx

small = "eNpt1E1vwyAMBuB7/5RNnAiyaAJKpO5Gum5abz30/0szkISP5JY8emtsCB3fBo386v1l4icFjrRbpvhiYCZv4fvyyS8ImmDGER94g1UsgVsk3rDPoh0SGhwasU1GotoyCgyB5UwPv40M8FPKApx5bsJ1LAoUoPxFbx2GX2lOzUCPrFeEqM636viR9V6q4CxPJmlqVYKtNE3Gq/pOtNqDhQ6P6kAsWWfeCRfqAnysGmfnSXmyorNVh9CvpL8TPWQlr3aFvd9VVeyXbKm8i6nuo1YKqtsshc40jbXKcLSHrORssWe7EphGKa7GWdfqoQJ/B5T6bVSmCpvavJNWdrLWIWZbDV+l9vsJFWpBqFrHeMa1bhOLqVbFqmVdN01stLjX2p9mw5dqgG9j1iWdJvfblZrqcoX+RHWZDTcg7XrZ73U9+SqrDWdFm40asy9ha12nUKWm76zqLGu1Wtr1UAGeJ+qLfdh1v0Px30Lz7iAsMPIFyxo6Swrvf13JXNk="
snarks = "eNp9lM1vG0UYxt+Z8XrX6117vfbuxk78kd04pVJVFQ4oSGnGIWqcCqQ0qdoicTBSRUXFoUL8Wa0Qf0E595wjXCJRIT56gLbcSnienVy4cPk9z8z7zjvvzI59cXH7qy/3F8t7+0/Ci4u7X9+yR3dX+/bAHtoluLD28NiuDhZ2BWs/R87J0uV/a+1iuThAmrUndvHA1hVOjlz0IaL2jj34b/TeN8vPVrcQWdiPWX+1fGKPLfLIB9aulvYI9n9Sj5eXqV/Yy1Qt2migQXhCKAPohuiw4RFNpjSZArR8oN0kgqYYlfaNLzrwfYaAsEnQpR6RAH26NQaGgAn7aSPgmlB00m2jkm6LmoQRXczNgIBo+TE3I2oXAJkhvJjFgFnQYV6Hm3aYTARdzBEhMQy7rlEnTYgZZCYRvd5MXCRjk0QCDODqJgveQ8GTFIwDBYeTohDTDwfaSeAkWmPiVFSvPRMda6DTALocdmMgoeslQNoFMqZUEYGoCYNInCgnPqTVDpUT7cTUwsKUsORtlfw0JW+h5C2UvAWidgHQYzTzSl4ZMCLGDIwzYDoGZozO4EyqcnGCVWYAqVi6YumKpYnaBRVLV/wkFUtXLA1UvQoLs8Lb4lfY4lcAckNwbhQCmxyW/ha+RV6YOQvPmUR4wCgANji34c+ZORcT54V2EkF0kQfbPNcVdnDl0pWz93iaq2zoKhu6xiaAYYsIr9UbNq9zw+t8ATcYv8EmgZjox8CoBZREhSGPo99HL8MP3INx0vzQjXb4UHb4Rnb4fIA1DmdrO3wauXYSOIk+YuIu3oMm6FK6tHbJ7mV0wLkBXUFX1I7RCd2kAKYMTFNgxmFJV/aBiq4a7NYP0zhpOvEpaYaVfOLGSdNJWEvRcOI58Z1cxjqQNGNbkDzY5c3k5ia7v8lOCbppAcwGQAXHjZUT30kEGeBKnER7XEskezzbXr2JceJZzlvOA+UEqDBklXDhfoiHovpEFhExMKQbwsl2+0ikJ0f4YQqdolO3OUfQzdNPRPmNT5EcEfMTkVF6IoqQdbr19BTJ0SnWdk65GzDqA+uAzHv3MecTrfsiQzpChi261kokS4BxdyWKkHFClzwU/LwJ9Ygpjxh4LOLJY1GEeOopAvopjlUjwTCnIyRPnmHz7Jkoh/w7Vvke9bLnIn3vOTbXRAKMIsyNesCYcwR2o0t+EFVmL0Q2zQtRm40zUWvJGS/xDEfoARuaSH7E37T5SdT2+Jz1zlnvnPV+FinClyLdCJh3X6KXwS+YC34V1VC/oUr0Oy628wfdKx7rFa6u+FNUHAHb8V+iuj7RAnr6NYqOXouqkjeoEr0RVXTgSg1Xtd+KTEZvRU2Tv1Gl/Q6dmne89n/QnydKZZ5WqhcDA89T0g48zHXgckDNIiL1MYzGCt1PFG5jCtedKZxyT6G1O0z5F5TB0jM="

def unpack(s):
    return zlib.decompress(base64.b64decode(s))
def targets():
    bases = unpack(small).splitlines()
    data = unpack(snarks)
    graphs, pos = [], 0
    while pos < len(data):
        j, = struct.unpack_from("<H",data,pos)
        pos += 2
        if j==65535:
            end=data.index(b"\n",pos)
            h=nx.from_graph6_bytes(data[pos:end])
            pos=end+1
        else:
            h=graphs[j].copy()
            typ,x,y=data[pos:pos+3];pos+=3
            n=len(h)
            if typ<3:
                e=sorted(tuple(sorted(e)) for e in h.edges)
                (a,b),(c,d)=e[x],e[y]
                h.remove_edges_from(((a,b),(c,d)))
                if typ==1:c,d=d,c
                h.add_edges_from(((a,c),(b,d)) if typ<2 else ((a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)))
            else:
                z,k=data[pos:pos+2];pos+=2
                cyc=(x,y,z,n,n+1)
                out=sorted(set.union(*(set(h[v]) for v in cyc[:3]))-set(cyc[:3]))
                q=(out[0],)+next(it.islice(it.permutations(out[1:]),k,None))
                h.remove_edges_from(list(h.edges(cyc[:3])))
                h.add_nodes_from((n,n+1))
                h.add_edges_from(zip(cyc,cyc[1:]+cyc[:1]))
                h.add_edges_from(zip(cyc,q))
        graphs.append(h)
        if len(h)>16:
            g=nx.Graph()
            g.add_nodes_from(range(len(h)))
            g.add_edges_from(h.edges)
            bases.append(nx.to_graph6_bytes(g,header=False).strip())
    return sorted(bases)
bases=targets()
print("Base orders:", sorted(Counter(s[0]-63 for s in bases).items()),flush=True)
lib=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
using Row=uint16_t;
using T=array<Row,8>;
using Ports=array<int,4>;
int ix(U h){return __builtin_ctz(h);}
int pc(U h){return __builtin_popcount(h);}
U B(int i){return U(1)<<i;}
struct G{
    int n=0;U a[28]{};
    void add(int i,int j){a[i]|=B(j);a[j]|=B(i);}
    void del(int i,int j){a[i]&=~B(j);a[j]&=~B(i);}
    G(string s=""){if(s.empty())return;n=s[0]-63;int k=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1)add(i,j);}
};
struct DS{
    vector<int> p;
    DS(int n):p(n){iota(p.begin(),p.end(),0);}
    int find(int i){return i==p[i]?i:p[i]=find(p[i]);}
    void join(int i,int j){i=find(i);j=find(j);p[max(i,j)]=min(i,j);}
};
using Edge=pair<int,int>;
struct Orb{
    G g;vector<Edge> e;int idx[28][28]{},m,f[28]{},nb[28]{},order[28]{},im[42]{};
    vector<Edge> pairs;DS de,dp;
    Orb(G g):g(g),m(3*g.n/2),de(m),dp(m*m){
        for(int i=0;i<g.n;i++)for(U s=g.a[i]&~(B(i+1)-1);s;s&=s-1){
            int j=ix(s);idx[i][j]=idx[j][i]=e.size();e.emplace_back(i,j);}
        assert((int)e.size()==m);
        for(int i=0;i<m;i++)for(int j=0;j<i;j++){
            auto [a,b]=e[i];auto [c,d]=e[j];if(a!=c&&a!=d&&b!=c&&b!=d)pairs.emplace_back(i,j);}
        U seen=0;
        for(int t=0;t<g.n;t++){
            int best=-1,v=-1;
            for(int i=0;i<g.n;i++)if(!(B(i)&seen)&&pc(seen&g.a[i])>best){best=pc(seen&g.a[i]);v=i;}
            order[t]=v;nb[t]=seen&g.a[v];seen|=B(v);
        }
        aut(0,B(g.n)-1);
    }
    void aut(int t,U free){
        if(!free){
            for(int i=0;i<m;i++){auto [u,v]=e[i];im[i]=idx[f[u]][f[v]];de.join(i,im[i]);}
            for(auto [i,j]:pairs){int a=im[i],b=im[j];dp.join(i*m+j,max(a,b)*m+min(a,b));}
            return;
        }
        U opt=free;
        for(U z=nb[t];z;z&=z-1)opt&=g.a[f[ix(z)]];
        for(;opt;opt&=opt-1){U h=opt&-opt;f[order[t]]=ix(h);aut(t+1,free^h);}
    }
    template<class Fn>void visit(Fn fn){
        vector<int> w(m*m);
        for(auto [i,j]:pairs)++w[dp.find(i*m+j)];
        for(auto [i,j]:pairs)if(int k=w[i*m+j]){
            auto [a,b]=e[j];auto [c,d]=e[i];G h=g;h.del(a,b);h.del(c,d);
            fn(0,k,h,B(h.n)-1,Ports{a,b,c,d});}
        w.assign(m,0);for(int i=0;i<m;i++)++w[de.find(i)];
        for(int i=0;i<m;i++)if(w[i]){
            auto [u,v]=e[i];G h=g;h.del(u,v);
            U z=h.a[u],y=h.a[v];
            Ports p{ix(z),ix(z&(z-1)),ix(y),ix(y&(y-1))};
            for(int j=0;j<4;j++)h.del(j<2?u:v,p[j]);
            fn(1,w[i],h,(B(h.n)-1)^B(u)^B(v),p);}
    }
};
W queries=0;
struct S{
    U adj[28]{},two[28]{},three[28]{},all,ps=0,paint[4]{};
    Ports p;
    S(const G& g,U all,Ports p):all(all),p(p){
        for(int v:p)ps|=B(v);
        for(int v=0;v<g.n;v++){
            U z=g.a[v];adj[v]=z;two[v]=z;
            for(;z;z&=z-1)two[v]|=g.a[ix(z)];
            three[v]=two[v];for(z=two[v];z;z&=z-1)three[v]|=g.a[ix(z)];
        }
    }
    bool solve(U rem,U a,U b,U c,U d){
        if(!rem)return true;
        if(rem&~(a|b|c|d))return false;
        U ab=a&b,cd=c&d,ax=a|b,cx=c|d;
        U k=rem&~(ab|cd|(ax&cx));
        if(!k)k=rem&~((ab&cx)|(cd&ax));
        if(!k)k=rem&~(ab&cd);
        if(!k)k=rem;
        U h=k&-k;int v=ix(h);rem^=h;
        if((h&a)&&solve(rem,a&~adj[v],b,c,d)){paint[0]|=h;return true;}
        if((h&b)&&solve(rem,a,b&~adj[v],c,d)){paint[1]|=h;return true;}
        if((h&c)&&solve(rem,a,b,c&~two[v],d)){paint[2]|=h;return true;}
        if((h&d)&&solve(rem,a,b,c,d&~three[v])){paint[3]|=h;return true;}
        return false;
    }
    T low(){
        T tab{};
        U zone[16]{},port[16]{};
        for(int m=1;m<16;m++){int v=p[ix(m)];zone[m]=zone[m&(m-1)]|adj[v];port[m]=port[m&(m-1)]|B(v);}
        for(int m=0;m<8;m++){
            if((port[m]&zone[m])||(port[15^m]&zone[15^m]))continue;
            Row yes=0,no=0;
            for(int i=0;i<16;i++){
                int q=i==0?15:i==1?0:i-1;
                if((yes|no)&B(q))continue;
                fill(paint,paint+4,0);++queries;
                if(solve(all^ps,all&~zone[m],all&~zone[15^m],all,all&~zone[q])){
                    int far=0;for(int j=0;j<4;j++)if(!(paint[3]&adj[p[j]]))far|=1<<j;
                    assert((q&far)==q);
                    for(int t=far;;t=(t-1)&far){yes|=B(t);if(!t)break;}
                }else{for(int t=0;t<16;t++)if((q&t)==q)no|=B(t);}
            }
            assert((yes|no)==65535&&!(yes&no));tab[m]=yes;
        }
        return tab;
    }
};
struct Perm{
    Ports p;int perm[16]{};
    Perm(Ports p):p(p){for(int i=0;i<16;i++)for(int j=0;j<4;j++)perm[i]|=((i>>p[j])&1)<<j;}
    T move(T x)const{
        T y{};for(int i=0;i<8;i++){
            int m=min(perm[i],15^perm[i]);for(U z=x[i];z;z&=z-1)y[m]|=B(perm[ix(z)]);}
        return y;
    }
};
T dual(T x){
    T y{};for(int i=0;i<8;i++)for(U z=x[i];z;z&=z-1)y[i]|=B(15^ix(z));return y;
}
bool hits(const T& a,const T& d){for(int m=0;m<8;m++)if(a[m]&d[m])return true;return false;}
'''
main=r'''
struct Count{W cnt=0,wt=0;void add(int w){cnt++;wt+=w;}};
int main(){
    map<T,Count> pool[2],small[2];W cnt[2]{},wt[2]{};
    vector<Perm> perms;Ports p{0,1,2,3};do{perms.emplace_back(p);}while(next_permutation(p.begin(),p.end()));
    string code;int id=0,n0=0;
    while(getline(cin,code)){
        G g(code);
        if(n0&&g.n!=n0)cerr<<"through "<<n0<<" orbits "<<cnt[0]<<" "<<cnt[1]<<" queries "<<queries<<endl;
        n0=g.n;Orb o(g);
        o.visit([&](int side,int mult,const G& h,U all,Ports p){
            S s(h,all,p);T t=s.low();
            if(side)t=dual(t);
            pool[side][t].add(mult);
            if(g.n<=16)small[side][t].add(mult);
            ++cnt[side];wt[side]+=mult;
        });++id;
    }
    cout<<"Combined bases "<<id<<" deletion orbits "<<cnt[0]<<" "<<cnt[1]<<" deletion weights "<<wt[0]<<" "<<wt[1]
        <<" exact all-low clearance queries "<<queries<<endl;
    for(auto types:{small,pool}){
        W total=0,bad=0,totalw=0,badw=0,badtypes=0;
        map<T,Count> permuted;
        for(auto& [x,c]:types[0])for(auto& p:perms){
            auto& d=permuted[p.move(x)];d.cnt+=c.cnt;d.wt+=c.wt;}
        set<T> nl,nr;
        for(auto& [x,c]:permuted)for(auto& [y,d]:types[1]){
            W k=c.cnt*d.cnt,w=c.wt*d.wt;total+=k;totalw+=w;
            if(!hits(x,y)){bad+=k;badw+=w;++badtypes;nl.insert(x);nr.insert(y);}
        }
        cout<<"all-low types left, left permuted, right "<<types[0].size()<<" "<<permuted.size()<<" "<<types[1].size()
            <<" total orbit/matching "<<total<<" labelled "<<totalw<<" no all-low "<<bad<<" "<<badw
            <<" distinct unresolved type pairs "<<badtypes<<" affected left/right types "<<nl.size()<<" "<<nr.size()<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    w=pathlib.Path(name)
    (w/"g.cpp").write_text(lib+main)
    subprocess.run(["g++","-O3","-std=c++17","g.cpp","-o","g"],cwd=w,check=True)
    t=time.monotonic()
    subprocess.run(["./g"],cwd=w,input=b"\n".join(bases)+b"\n",check=True,timeout=265)
    print("Elapsed seconds",round(time.monotonic()-t,2),flush=True)
print("Reusable compressed C++ library:",base64.b64encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
```

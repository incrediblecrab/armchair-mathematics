```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

# Rebuild in this run: the previous sandbox's files did not persist.
# Print a compressed copy of the census library so later runs can regenerate
# exactly the same kernel order without depending on filesystem persistence.
lib = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=uint8_t;
using U=uint64_t;
inline U bit(int i){return U(1)<<i;}
inline int ix(U x){return __builtin_ctzll(x);}
inline int pc(U x){return __builtin_popcountll(x);}
inline void ck(bool x){if(!x){cerr<<"invariant failure\n";abort();}}
using Perm=array<B,40>;
struct Map {
    int n=4;
    B f[16][16]{},r[16][16]{},deg[16]{};
    unsigned adj[16]{};
    void face(int a,int b,int c){
        f[a][b]=c; f[b][c]=a; f[c][a]=b;
        r[a][c]=b; r[b][a]=c; r[c][b]=a;
    }
    void edge(int a,int b,int sign=1){
        adj[a]^=1u<<b; adj[b]^=1u<<a; deg[a]+=sign; deg[b]+=sign;
    }
    int tag(int a) const {
        int s=0,q=0;
        for(U z=adj[a];z;z&=z-1){int k=deg[ix(z)];s+=k;q+=k*k;}
        return (deg[a]*256+s)*4096+q;
    }
    string packed() const {
        string p;
        for(int a=0;a<n;++a)for(U z=adj[a];z;z&=z-1){
            int b=ix(z),c=f[a][b];
            if(b>a&&c>a){p.push_back(a);p.push_back(b);p.push_back(c);}
        }
        ck(int(p.size())==3*(2*n-4));return p;
    }
    Map()=default;
    Map(const string &p){
        n=(int(p.size())/3+4)/2;
        for(int i=0;i<int(p.size());i+=3){
            int a=p[i],b=p[i+1],c=p[i+2];face(a,b,c);
            for(auto e:{pair<int,int>{a,b},{b,c},{c,a}})
                if(!(adj[e.first]&(1u<<e.second)))edge(e.first,e.second);
        }
    }
    // Rooted traversal of the rotation system, with either orientation.
    // For automorphisms compare with the FIRST code, for keys use the minimum.
    string code(int root,const int *tags,vector<array<B,16>> *autos=nullptr)const{
        int second=1<<30,len=7*n-12;
        for(int a=0;a<n;++a)if(tags[a]==root)
            for(U z=adj[a];z;z&=z-1)second=min(second,tags[ix(z)]);
        array<B,112> ref{},buf{};ref.fill(255);
        array<B,16> initial{};
        bool have=false;
        for(int a=0;a<n;++a)if(tags[a]==root)
        for(U z=adj[a];z;z&=z-1){
            int b=ix(z);if(tags[b]!=second)continue;
            for(int sign=0;sign<2;++sign){
                const auto &next=sign?r:f;
                B id[16],ord[16],base[16];
                memset(id,255,16);id[a]=0;ord[0]=a;base[a]=b;
                int cnt=1,h=0,cmp=0;
                for(int j=0;j<cnt;++j){
                    int v=ord[j],w=base[v],old=h;
                    buf[h++]=deg[v];
                    for(int t=0;t<deg[v];++t){
                        if(id[w]==255){id[w]=cnt;ord[cnt++]=w;base[w]=v;}
                        buf[h++]=id[w];w=next[v][w];
                    }
                    if(!cmp)cmp=memcmp(buf.data()+old,ref.data()+old,h-old);
                    if(autos?(have&&cmp!=0):cmp>0)break;
                }
                if(autos){
                    if(!have){memcpy(initial.data(),ord,n);ref=buf;have=true;cmp=0;}
                    if(!cmp){
                        ck(h==len);array<B,16> g{};
                        for(int j=0;j<n;++j)g[initial[j]]=ord[j];
                        autos->push_back(g);
                    }
                }else if(cmp<0){ck(h==len);ref=buf;}
            }
        }
        return string((const char*)ref.data(),len);
    }
};
template<class Fn> void levels(int maxn,Fn fn){
    vector<string> cur{string("\0\1\2\0\3\1\0\2\3\1\3\2",12)};
    const int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722,124847};
    for(int n=4;n<=maxn;++n){
        ck(int(cur.size())==known[n]);
        fn(n,cur);
        if(n==maxn)break;
        vector<string> out;unordered_set<string> seen;
        for(const auto &p:cur){
            Map t(p);
            for(int v=0;v<n;++v){
                int k=t.deg[v];B row[32];row[0]=ix(t.adj[v]);
                for(int j=1;j<k+3;++j)row[j]=t.f[v][row[j-1]];
                for(int l=1;l<=3&&2*l<=k;++l){
                    int md=l+2,sm=0;
                    for(int j=0;j<n;++j)sm+=(j!=v&&t.deg[j]<md);
                    if(sm>2)continue;
                    for(int i=0;i<k;++i){
                        int a=row[i],b=row[i+l];
                        if(sm!=(t.deg[a]<md)+(t.deg[b]<md)||
                           t.deg[a]+1<md||t.deg[b]+1<md)continue;
                        Map h=t;++h.n;
                        for(int j=i+1;j<i+l;++j)h.edge(v,row[j],-1);
                        h.edge(v,n);
                        for(int j=i;j<=i+l;++j)h.edge(n,row[j]);
                        for(int j=i;j<i+l;++j)h.face(n,row[j],row[j+1]);
                        h.face(v,a,n);h.face(v,n,b);
                        if(n==14&&count(h.deg,h.deg+h.n,3)>1)continue;
                        int root=h.tag(n),tags[16];tags[n]=root;
                        bool ok=true;
                        for(int j=0;j<n;++j)if((tags[j]=h.tag(j))<root){ok=false;break;}
                        if(ok&&seen.insert(h.code(root,tags)).second)out.push_back(h.packed());
                    }
                }
            }
        }
        cur.swap(out);
    }
}
struct Kernel{
    int n,nv,m=0,nt=0;
    int a[40]{},b[40]{},pa[40]{},pb[40]{},id[16][16]{};
    U star[16]{},touch[40]{},clash[40]{},tri[16]{};
    vector<Perm> aut;
    Kernel(const string &p,const Map &t){
        n=t.n;nv=p.size()/3;
        fill(pa,pa+40,-1);
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(t.adj[i]&(1u<<j)){
            id[i][j]=id[j][i]=m;a[m]=i;b[m]=j;
            star[i]|=bit(m);star[j]|=bit(m);++m;
        }
        for(int i=0;i<nv;++i)for(int j=0;j<3;++j){
            int e=id[(int)p[3*i+j]][(int)p[3*i+(j+1)%3]];
            if(pa[e]<0)pa[e]=i;else pb[e]=i;
        }
        for(int i=0;i<n;++i)if(t.deg[i]==3){
            for(int j=0;j<nt;++j)ck(!(tri[j]&star[i]));
            tri[nt++]=star[i];
        }
        for(int e=0;e<m;++e){
            int v=a[e],w=b[e];touch[e]=star[v]|star[w];
            clash[e]=touch[e]&~(bit(e)|bit(id[v][t.f[v][w]])|bit(id[v][t.r[v][w]])|
                bit(id[w][t.f[w][v]])|bit(id[w][t.r[w][v]]));
        }
        int tags[16],root=1<<30;
        for(int i=0;i<n;++i)root=min(root,tags[i]=t.tag(i));
        vector<array<B,16>> ga;t.code(root,tags,&ga);
        for(auto &g:ga){
            Perm q{};for(int e=0;e<m;++e)q[e]=id[g[a[e]]][g[b[e]]];aut.push_back(q);
        }
        ck(!aut.empty());
    }
    bool rep(U s,U d)const{
        for(size_t j=1;j<aut.size();++j){
            U x=0,y=0;
            for(U z=s;z;z&=z-1)x|=bit(aut[j][ix(z)]);
            if(x<s)return false;
            if(x==s){for(U z=d;z;z&=z-1)y|=bit(aut[j][ix(z)]);if(y<d)return false;}
        }
        return true;
    }
    void graph(U s,U d,unsigned *adj)const{
        memset(adj,0,27*sizeof(unsigned));int v=nv;
        for(int e=0;e<m;++e){
            int h=pa[e],l=((s>>e)&1)+2*((d>>e)&1);
            while(l--){adj[h]|=1u<<v;adj[v]|=1u<<h;h=v++;}
            adj[h]|=1u<<pb[e];adj[pb[e]]|=1u<<h;
        }
        ck(v==27);
    }
};
struct Orbits{
    int N=0,cost[40]{};
    U blocks[40]{},touch[40]{},clash[40]{},tri[16]{},hit[40]{},two[40]{};
    U P=0,Q=0,bycost[41]{},faces;
    Orbits(const Kernel &k,const Perm &g){
        faces=bit(k.nt)-1;
        U left=bit(k.m)-1;
        while(left){
            int e=ix(left),h=e;
            do{blocks[N]|=bit(h);left^=bit(h);h=g[h];}while(h!=e);
            ++N;
        }
        for(int i=0;i<N;++i){
            U b=blocks[i],t=0,c=0;bool single=true,dbl=true;
            for(U z=b;z;z&=z-1){
                int e=ix(z);t|=k.touch[e];c|=k.clash[e];
                if(k.clash[e]&b)single=false;
                if((k.touch[e]&~bit(e))&b)dbl=false;
            }
            cost[i]=pc(b);bycost[cost[i]]|=bit(i);
            if(single)P|=bit(i);
            if(dbl)Q|=bit(i);
            for(int j=0;j<N;++j){
                if(t&blocks[j])touch[i]|=bit(j);
                if(c&blocks[j])clash[i]|=bit(j);
            }
            for(int j=0;j<k.nt;++j)if(b&k.tri[j]){
                hit[i]|=bit(j);tri[j]|=bit(i);
                if(pc(b&k.tri[j])>=2)two[i]|=bit(j);
            }
        }
    }
    template<bool list,class Fn>
    U visit(int d,U p,U q,U n2,U n1,U s,U t,Fn &fn)const{
        if(2*pc(n2)+pc(n1)>d)return 0;
        if(!d){if constexpr(list)fn(s,t);return 1;}
        if(!p)return 0;
        U opts=p;
        if(n1|n2)opts&=tri[ix(n1|n2)];
        else if constexpr(!list){
            U one=p&bycost[1];
            if(d==1)return pc(one);
            if(d==2){
                U v=pc(p&bycost[2])+pc(q&bycost[1]);
                while(one){int i=ix(one);one&=one-1;v+=pc(one&~clash[i]);}
                return v;
            }
        }
        U ans=0;
        while(opts){
            int i=ix(opts);U b=bit(i);opts^=b;p^=b;bool dbl=q&b;q&=~b;
            if(cost[i]>d)continue;
            U h=hit[i],r=n2&~h;
            ans+=visit<list>(d-cost[i],p&~clash[i],q&~touch[i],r,
                          (n1&~h)|(n2&h&~two[i]),s|blocks[i],t,fn);
            if(dbl&&2*cost[i]<=d)
                ans+=visit<list>(d-2*cost[i],p&~touch[i],q&~touch[i],r,n1&~h,
                                 s,t|blocks[i],fn);
        }
        return ans;
    }
    template<bool list,class Fn>
    U run(int d,bool noCopy,Fn &fn)const{
        return visit<list>(d,P,Q,noCopy?faces:0,noCopy?0:faces,0,0,fn);
    }
};
'''
main = r'''
int main(){
    auto start=chrono::steady_clock::now();
    levels(15,[&](int n,const vector<string>&cur){
        if(n<9)return;
        int d=31-2*n;
        U total=0,special=0,labeled=0,nk=0,positive=0,prism=0;
        U bytri[16][2]{};
        for(const auto &p:cur){
            Map t(p);int nt=count(t.deg,t.deg+n,3);
            if(nt>d)continue;
            Kernel k(p,t);++nk;
            U a=0,b=0;auto unused=[](U,U){abort();};
            for(size_t j=0;j<k.aut.size();++j){
                Orbits o(k,k.aut[j]);
                U x=o.run<false>(d,false,unused);
                U y=!nt?x:(2*nt>d?0:o.run<false>(d,true,unused));
                ck(y<=x);a+=x;b+=y;if(!j)labeled+=x;
            }
            ck(a%k.aut.size()==0&&b%k.aut.size()==0);
            a/=k.aut.size();b/=k.aut.size();
            if(n<=10){
                U aa=0,bb=0;
                auto check=[&](U s,U z){
                    if(!k.rep(s,z))return;
                    unsigned adj[27];k.graph(s,z,adj);bool copy=false;
                    for(int x=k.nv;x<27;++x){
                        int u=ix(adj[x]),v=ix(adj[x]&(adj[x]-1));
                        ck(!(adj[u]&(1u<<v)));
                        if((adj[u]&adj[v])&~(1u<<x))copy=true;
                    }
                    ++aa;if(!copy)++bb;
                };
                Orbits(k,k.aut[0]).run<true>(d,false,check);
                ck(a==aa&&b==bb);
            }
            total+=a;special+=b;positive+=(a>0);
            bytri[nt][0]+=a;bytri[nt][1]+=b;
            if(count(t.deg,t.deg+n,n-2)==2&&count(t.deg,t.deg+n,4)==n-2){
                int u=find(t.deg,t.deg+n,n-2)-t.deg;
                int v=find(t.deg+u+1,t.deg+n,n-2)-t.deg;
                if(!(t.adj[u]&(1u<<v)))prism+=a;
            }
        }
        int prisms[]={0,2,0,105,0,1116,0,1593,0,158,0,0,0,0};
        ck(prism==U(prisms[d]));
        cout<<"d="<<d<<" kernels="<<nk<<" positive="<<positive
            <<" labeled-on-fixed-kernels="<<labeled<<" reduced-classes="<<total
            <<" with-copy="<<total-special<<" requiring-test="<<special
            <<" prism-check="<<prism<<" seconds="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        cout<<"  kernel triangles:(all,no-copy)";
        for(int i=0;i<16;++i)if(bytri[i][0])
            cout<<" "<<i<<":("<<bytri[i][0]<<","<<bytri[i][1]<<")";
        cout<<endl;
    });
}
'''
packed = base64.b85encode(zlib.compress(lib.encode(),9)).decode()
print("REUSABLE_LIB_B85",packed,flush=True)
with tempfile.TemporaryDirectory(prefix="ht27_count_") as tmp:
    path=Path(tmp)
    (path/"count.cc").write_text(lib+main)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"count.cc"),
                    "-o",str(path/"count")],check=True)
    subprocess.run([str(path/"count")],check=True,timeout=277)
```

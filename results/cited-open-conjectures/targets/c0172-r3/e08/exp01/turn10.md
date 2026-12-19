```python
from pathlib import Path
import tempfile, subprocess

# At order 18, a chorded root with a piece larger than the tested
# order-16 seam tables can only be an order-17 piece plus one triangle.
# Test those ears (including their degree-two protection), then the bare
# chordless order-18 roots. Stream the final sphere layer to save memory.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using B=unsigned;using U=uint64_t;using G=array<B,19>;using Key=array<U,3>;
int lo(B v){return __builtin_ctz(v);}int wt(B v){return __builtin_popcount(v);}
int lu(U v){return __builtin_ctzll(v);}int wc(U v){return __builtin_popcountll(v);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
struct Hash{size_t operator()(const Key&k)const{
    U a=k[0]*0x9e3779b97f4a7c15ULL+k[1],b=k[2]^((a^(a>>31))*0x94d049bb133111ebULL);
    return b^(b>>29);
}};
Key canon(const G&g,int n){
    int d[19],fr[19][19]={},op[19][19];
    for(int u=0;u<n;u++)d[u]=wt(g[u]);
    for(int u=0;u<n;u++)for(B q=g[u];q;q&=q-1){
        int v=lo(q);B z=g[u]&g[v];assert(wt(z)==2);
        op[u][v]=lo(z)^lo(z&(z-1));++fr[d[u]][d[v]];
    }
    int best=9999,du=0,dv=0;
    for(int i=4;i<n;i++)for(int j=4;j<n;j++)
        if(fr[i][j]&&fr[i][j]<best)best=fr[i][j],du=i,dv=j;
    Key out{~U(0),~U(0),~U(0)};
    for(int a=0;a<n;a++)if(d[a]==du)for(B b=g[a];b;b&=b-1){
        int h=lo(b);if(d[h]!=dv)continue;
        for(B c=g[a]&g[h];c;c&=c-1){
            int id[19]={},q[19],st[19],pr[19],end=1;
            q[0]=a;id[a]=1;st[a]=h;pr[a]=lo(c);Key k{};
            for(int j=0;j<end;j++){
                int u=q[j],v=st[u],p=pr[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;st[v]=u;pr[v]=op[u][v]^p;
                    }
                    int i=id[v]-1;
                    if(j<i){int z=i*(i-1)/2+j;k[z/64]|=U(1)<<(z%64);}
                    int w=op[u][v]^p;p=v;v=w;
                }while(v!=st[u]);
            }
            assert(end==n);out=min(out,k);
        }
    }
    return out;
}
bool contractible(const G&g,int u,int v){
    B z=g[u]&g[v];
    for(B q=z;q;q&=q-1)if(wt(g[lo(q)])==4)return false;
    B a=g[u]&~(z|(1u<<v)),b=g[v]&~(z|(1u<<u));
    for(;a;a&=a-1)if(g[lo(a)]&b)return false;
    return true;
}
bool preferred(const G&g,int n,int s,int t){
    int d[19];for(int i=0;i<n;i++)d[i]=wt(g[i]);
    int m=min(d[s],d[t]),M=max(d[s],d[t]);
    for(int i=0;i<n;i++)if(d[i]<=m)for(B q=g[i];q;q&=q-1){
        int j=lo(q);
        if(d[j]>=d[i]&&(d[i]<m||d[j]<M)&&contractible(g,i,j))return false;
    }
    return true;
}
template<class F> void children(const G&p,int n,unordered_set<Key,Hash>&seen,F f){
    for(int u=0;u<n;u++){
        int cyc[19],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
        do{cyc[k++]=v;int w=lo((p[u]&p[v])&~(1u<<last));last=v;v=w;}while(v!=cyc[0]);
        for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
            if(!i&&j==k-1)continue;
            G h=p;
            for(int l=i+1;l<j;l++){del(h,u,cyc[l]);add(h,n,cyc[l]);}
            add(h,u,n);add(h,n,cyc[i]);add(h,n,cyc[j]);
            if(preferred(h,n+1,u,n)&&seen.insert(canon(h,n+1)).second)f(h);
        }
    }
}
struct Flip{
    B V,ends[51];U inc[19]={},ban[19]={},conf[51]={},face[34],E;int nf=0;
    Flip(const G&g,int n){
        V=(1u<<n)-1;
        int id[19][19]={},ne=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1){
            int e=ne++;U b=U(1)<<e;id[i][j]=e;ends[e]=(1u<<i)|(1u<<j);
            inc[i]|=b;inc[j]|=b;
            for(B q=ends[e]|(g[i]&g[j]);q;q&=q-1)ban[lo(q)]|=b;
        }
        E=(U(1)<<ne)-1;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)
            for(int k=j+1;k<n;k++)if((g[i]&g[j])>>k&1){
                U x=face[nf++]=(U(1)<<id[i][j])|(U(1)<<id[i][k])|(U(1)<<id[j][k]);
                for(U q=x;q;q&=q-1)conf[lu(q)]|=x;
            }
        assert(ne==3*n-6&&nf==2*n-4);
    }
    bool rec(B need,U av,U&out){
        if(!need){out=0;return true;}
        U ch=0;int best=99;
        for(B q=need;q;q&=q-1){
            U opts=inc[lo(q)]&av;int k=wc(opts);
            if(!k)return false;
            if(k<best)best=k,ch=opts;
        }
        for(;ch;ch&=ch-1){
            int e=lu(ch);if(rec(need&~ends[e],av&~conf[e],out)){out|=U(1)<<e;return true;}
        }
        return false;
    }
    bool cover(int p){
        B need=V^(1u<<p);U out;
        if(!rec(need,E&~ban[p],out))return false;
        assert(!(out&ban[p]));
        for(B q=need;q;q&=q-1)assert(out&inc[lo(q)]);
        for(int i=0;i<nf;i++)assert(wc(out&face[i])<=1);
        return true;
    }
};
using D=array<B,4>;
struct Color{
    G nb{},neq{};B V,dem=0,anchor=0;D sol{};
    Color(const G&g,B vertices,B different=0):V(vertices){
        if(different)clique(different);
        for(B q=V;q;q&=q-1){
            int i=lo(q);nb[i]=g[i]&V;int k=wt(nb[i]);
            if(k>=3)dem|=1u<<i;
            if(k==2||k==3)clique(nb[i]);
        }
        if(!anchor)anchor=V&-V;
    }
    void clique(B t){
        if(wt(t)>wt(anchor))anchor=t;
        for(B q=t;q;q&=q-1)neq[lo(q)]|=t^(q&-q);
    }
    bool rec(D d,D sent){
        for(;;){
            if((d[0]|d[1]|d[2]|d[3])!=V)return false;
            bool change=false;
            for(int c=0;c<4;c++){
                B z=d[c]&~(d[c^1]|d[c^2]|d[c^3]|sent[c]),cuts=0;sent[c]|=z;
                for(;z;z&=z-1)cuts|=neq[lo(z)];
                if(cuts&d[c]){d[c]&=~cuts;change=true;}
            }
            if(change)continue;
            for(int c=0;c<4;c++)for(int h=c+1;h<4;h++){
                B poss=d[c]|d[h],must=0;
                for(B q=dem;q;q&=q-1){
                    B z=nb[lo(q)]&poss;if(!z)return false;
                    if(!(z&(z-1)))must|=z;
                }
                for(int j=0;j<4;j++)if(j!=c&&j!=h&&(must&d[j])){d[j]&=~must;change=true;}
            }
            if(!change)break;
        }
        B free=V&~(sent[0]|sent[1]|sent[2]|sent[3]);
        if(!free){sol=d;return true;}
        int best=999,v=-1;
        for(B q=free;q;q&=q-1){
            int i=lo(q);B b=1u<<i;
            int k=!!(b&d[0])+!!(b&d[1])+!!(b&d[2])+!!(b&d[3]);
            int score=24*k-wt(neq[i]&free);if(score<best)best=score,v=i;
        }
        B b=1u<<v;
        for(int c=0;c<4;c++)if(d[c]&b){
            D next=d;for(int j=0;j<4;j++)if(c!=j)next[j]&=~b;
            if(rec(next,sent))return true;
        }
        return false;
    }
    bool solve(){
        D d={V,V,V,V};B a=anchor;
        for(int c=0;a;c++,a&=a-1)for(int j=0;j<4;j++)if(j!=c)d[j]&=~(a&-a);
        if(!rec(d,{}))return false;
        for(B q=V;q;q&=q-1){
            int i=lo(q),has=0,k=0;for(B cl:sol){has+=!!(cl&(q&-q));k+=!!(cl&nb[i]);}
            assert(has==1&&k>=min(wt(nb[i]),3));
        }
        return true;
    }
    bool distinct(B pair)const{
        for(B cl:sol)if((pair&cl)==pair)return false;
        return true;
    }
};
void unsat(const G&g,int n,int p,B ear){
    cout<<"NO ZERO graph: cone order "<<n<<" pole "<<p<<" ear neighbor mask "<<ear<<" rows";
    for(int j=0;j<n;j++)cout<<" "<<g[j];cout<<endl;exit(0);
}
int main(){
    auto t0=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    G oct{};for(int i=0;i<4;i++){add(oct,i,(i+1)%4);add(oct,i,4);add(oct,i,5);}
    vector<G> gs{oct};
    for(int n=6;n<18;n++){
        unordered_set<Key,Hash> seen;vector<G> next;
        for(const G&p:gs)children(p,n,seen,[&](const G&h){next.push_back(h);});
        gs.swap(next);
    }
    assert(gs.size()==836749);
    long long ec=0,base=0,actual=0;
    for(const G&g:gs){
        Flip f(g,18);
        for(int p=0;p<18;p++){
            U rim=f.ban[p]&~f.inc[p];assert(wc(rim)==wt(g[p]));
            if(f.cover(p)){ec+=wc(rim);continue;}
            B vs=f.V^(1u<<p);
            while(rim){
                B pair=f.ends[lu(rim)];Color col(g,vs,pair);
                if(col.solve()){
                    assert(col.distinct(pair));
                    U old=rim;
                    for(U q=old;q;q&=q-1)if(col.distinct(f.ends[lu(q)]))rim^=q&-q;
                    base+=wc(old)-wc(rim);
                }else{
                    // The pole label is reused for the ear; remove ALL old pole edges.
                    G h=g;
                    for(B q=h[p];q;q&=q-1)del(h,p,lo(q));
                    for(B q=pair;q;q&=q-1)add(h,p,lo(q));
                    Color fallback(h,f.V);
                    if(!fallback.solve())unsat(g,18,p,pair);
                    ++actual;rim&=rim-1;
                }
            }
        }
    }
    assert(ec+base+actual==836749LL*96);
    cout<<"18-vertex one-ear graphs from 17-vertex chordless pieces, raw markings: protected flip cover "<<ec
        <<" nondeficient base with distinct ear neighbors "<<base<<" unrestricted ear-only fallback "<<actual
        <<" seconds "<<sec()<<endl;

    unordered_set<Key,Hash> seen;seen.reserve(4600000);
    long long cv=0,noc=0,maskpairs=0;size_t stop=0;
    for(const G&parent:gs){
        children(parent,18,seen,[&](const G&g){
            Flip f(g,19);
            for(int p=0;p<19;p++){
                if(f.cover(p)){++cv;maskpairs+=1LL<<(34-wt(g[p]));}
                else{
                    Color col(g,f.V^(1u<<p));
                    if(!col.solve())unsat(g,19,p,0);
                    ++noc;
                }
            }
        });
        ++stop;
        if(!(stop%2048)&&sec()>267)break;
    }
    cout<<"18-vertex bare chordless disks: parent interval [0,"<<stop<<") of "<<gs.size()
        <<"; distinct generated 19-spheres "<<seen.size()<<"; covered "<<cv
        <<"; no-cover exact D*=0 "<<noc<<"; all-mask pairs from covers "<<maskpairs
        <<"; seconds "<<sec()<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p=Path(name).resolve()
    (p/"study.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"study.cpp"),"-o",str(p/"study")],check=True)
    subprocess.run([str(p/"study")],check=True)
```

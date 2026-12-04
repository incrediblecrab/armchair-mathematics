```python
from pathlib import Path
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using G=array<unsigned,18>;
using U=uint64_t;
int bit(unsigned x){return __builtin_ctz(x);}
int pop(unsigned x){return __builtin_popcount(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}

string key(const G&g,int n){
    int d[18],freq[18][18]={},opp[18][18];
    for(int u=0;u<n;u++)d[u]=pop(g[u]);
    for(int u=0;u<n;u++)for(unsigned q=g[u];q;q&=q-1){
        int v=bit(q);unsigned z=g[u]&g[v];assert(pop(z)==2);
        opp[u][v]=bit(z)^bit(z&(z-1));++freq[d[u]][d[v]];
    }
    int best=INT_MAX,du=0,dv=0;
    for(int i=4;i<n;i++)for(int j=4;j<n;j++)
        if(freq[i][j] && freq[i][j]<best)best=freq[i][j],du=i,dv=j;
    string out;
    for(int a=0;a<n;a++)if(d[a]==du)for(unsigned b=g[a];b;b&=b-1){
        int h=bit(b);if(d[h]!=dv)continue;
        for(unsigned c=g[a]&g[h];c;c&=c-1){
            int id[18]={},q[18],start[18],prev[18],end=1;
            q[0]=a;id[a]=1;start[a]=h;prev[a]=bit(c);
            string s;s.reserve(7*n);
            for(int j=0;j<end;j++){
                int u=q[j],v=start[u],p=prev[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;start[v]=u;prev[v]=opp[u][v]^p;
                    }
                    s.push_back(char(id[v]));int w=opp[u][v]^p;p=v;v=w;
                }while(v!=start[u]);
                s.push_back(0);
            }
            if(out.empty()||s<out)out=move(s);
        }
    }
    return out;
}

vector<G> generate(){
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    for(int n=6;n<16;n++){
        unordered_set<string> seen;vector<G> next;
        for(const G&p:gs)for(int u=0;u<n;u++){
            int cyc[18],k=0,v=bit(p[u]),last=bit(p[u]&p[v]);
            do{
                cyc[k++]=v;int w=bit((p[u]&p[v])&~(1u<<last));last=v;v=w;
            }while(v!=cyc[0]);
            for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
                if(i==0 && j==k-1)continue;
                G h=p;
                for(int l=i+1;l<j;l++){del(h,u,cyc[l]);add(h,n,cyc[l]);}
                add(h,u,n);add(h,n,cyc[i]);add(h,n,cyc[j]);
                if(seen.insert(key(h,n+1)).second)next.push_back(h);
            }
        }
        gs.swap(next);
    }
    return gs;
}

int memo[65536],stamp[65536],epoch=0;
int pm(const G&g,unsigned m){
    if(!m)return 1;
    if(stamp[m]==epoch)return memo[m];
    int u=bit(m),ans=0;unsigned rest=m&(m-1);
    for(unsigned q=g[u]&rest;q;q&=q-1)ans+=pm(g,rest^(q&-q));
    stamp[m]=epoch;return memo[m]=ans;
}
struct Instance{
    vector<array<int,3>> faces;
    vector<pair<int,int>> es;
    int id[16][16]={};
    U inc[16]={},conf[42]={};
    vector<U> fm;
    Instance(const G&g){
        for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)if(g[i]>>j&1){
            int e=es.size();es.emplace_back(i,j);id[i][j]=id[j][i]=e;
            inc[i]|=U(1)<<e;inc[j]|=U(1)<<e;
        }
        for(auto [i,j]:es)for(int k=j+1;k<16;k++)if((g[i]&g[j])>>k&1){
            faces.push_back({i,j,k});
            int a=id[i][j],b=id[i][k],c=id[j][k];
            U f=(U(1)<<a)|(U(1)<<b)|(U(1)<<c);
            fm.push_back(f);conf[a]|=f;conf[b]|=f;conf[c]|=f;
        }
        assert(es.size()==42 && faces.size()==28);
    }
    bool search(unsigned need,U avail,U used,U&out){
        if(!need){out=used;return true;}
        U choice=0;int best=100;
        for(unsigned q=need;q;q&=q-1){
            U opts=inc[bit(q)]&avail;int k=__builtin_popcountll(opts);
            if(k<best){best=k;choice=opts;if(!k)return false;}
        }
        for(;choice;choice&=choice-1){
            int e=__builtin_ctzll(choice);auto [u,v]=es[e];
            if(search(need&~((1u<<u)|(1u<<v)),avail&~conf[e],used|(U(1)<<e),out))
                return true;
        }
        return false;
    }
    void verify(U s,U forbidden){
        assert(!(s&forbidden));for(U a:inc)assert(s&a);
        for(U f:fm)assert(__builtin_popcountll(f&s)<=1);
    }
};
int main(){
    vector<G> gs=generate();assert(gs.size()==30926);
    long long markings=0,perfect=0,other=0,failed=0,allperfect=0,allcovered=0,sum=0;
    int mn=INT_MAX,mx=0;G extremal{};array<int,3> mark{};
    const unsigned full=65535;
    for(const G&g:gs){
        ++epoch;Instance h(g);int total=pm(g,full),p=0,c=0;
        int uses[42];
        for(int e=0;e<42;e++){
            auto [u,v]=h.es[e];uses[e]=pm(g,full^(1u<<u)^(1u<<v));
        }
        for(int f=0;f<28;f++){
            auto [a,b,d]=h.faces[f];++markings;
            // A perfect matching uses at most one of the triangle's three edges.
            int k=total-uses[h.id[a][b]]-uses[h.id[a][d]]-uses[h.id[b][d]];
            assert(k>=0);sum+=k;mx=max(mx,k);
            if(k<mn){mn=k;extremal=g;mark=h.faces[f];}
            if(k){++perfect;++p;++c;continue;}
            U s;
            if(h.search(full,((U(1)<<42)-1)&~h.fm[f],0,s)){
                h.verify(s,h.fm[f]);++other;++c;
            }else{
                if(failed<3){
                    cout<<"NO COVER adjacency masks:";for(int i=0;i<16;i++)cout<<" "<<g[i];
                    cout<<" outer "<<a<<" "<<b<<" "<<d<<"\n";
                }
                ++failed;
            }
        }
        allperfect+=(p==28);allcovered+=(c==28);
    }
    cout<<"cores "<<gs.size()<<" markings "<<markings<<" perfect "<<perfect
        <<" nonperfect_cover_only "<<other<<" no_cover "<<failed<<"\n";
    cout<<"cores all markings perfect "<<allperfect<<" all markings covered "<<allcovered<<"\n";
    cout<<"boundary-avoiding perfect matchings: min "<<mn<<" max "<<mx<<" sum "<<sum<<"\n";
    cout<<"certified marked mask pairs (including empty) "<<(perfect+other)*(1LL<<27)<<"\n";
    cout<<"minimum example adjacency masks:";
    for(int i=0;i<16;i++)cout<<" "<<extremal[i];
    auto [a,b,c]=mark;cout<<" outer "<<a<<" "<<b<<" "<<c<<"\n";
    if(mn){
        G g=extremal;del(g,a,b);del(g,b,c);del(g,a,c);++epoch;assert(pm(g,full)==mn);
        unsigned m=full;cout<<"one minimum-example flip certificate:";
        while(m){
            int u=bit(m);unsigned rest=m&(m-1),q=g[u]&rest;
            while(q && !pm(g,rest^(q&-q)))q&=q-1;
            assert(q);int v=bit(q);cout<<" "<<u<<"-"<<v;m=rest^(1u<<v);
        }
        cout<<"\n";
    }
}
'''
Path("marked16.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-std=c++17", "marked16.cpp", "-o", "marked16"], check=True)
subprocess.run(["./marked16"], check=True)
```

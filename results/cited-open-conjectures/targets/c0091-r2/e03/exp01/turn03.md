```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
using A=array<int,20>;
using E=array<int,2>;
int n;
int pc(unsigned a){return __builtin_popcount(a);}
int lo(unsigned a){return __builtin_ctz(a);}
void flip(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
bool connected(const G& g){
    unsigned seen=1,t=1;
    while(t){int i=lo(t);t&=t-1;unsigned a=g[i]&~seen;seen|=a;t|=a;}
    return pc(seen)==n;
}
string encode(const G& g,const A& o){
    string s(1,char(63+n));int k=0,w=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        w=2*w+((g[o[i]]>>o[j])&1);if(++k==6){s+=char(63+w);k=w=0;}
    }
    if(k)s+=char(63+(w<<(6-k)));return s;
}
G decode(const string& s){
    G g{};int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if(((s[1+k/6]-63)>>(5-k%6))&1)flip(g,i,j);
    return g;
}
void canon_rec(const G& g,A c,int nc,string& best){
    A o{};for(int i=0;i<n;i++)o[i]=i;
    while(nc<n){
        array<uint64_t,16> key{};
        for(int i=0;i<n;i++){
            key[i]=uint64_t(c[i])<<40;
            for(unsigned t=g[i];t;t&=t-1)key[i]+=uint64_t(1)<<(2*c[lo(t)]);
        }
        sort(o.begin(),o.begin()+n,[&](int a,int b){return key[a]<key[b];});
        c[o[0]]=0;int last=0;
        for(int j=1;j<n;j++){last+=key[o[j]]!=key[o[j-1]];c[o[j]]=last;}
        if(last+1==nc)break;nc=last+1;
    }
    if(nc==n){
        for(int i=0;i<n;i++)o[c[i]]=i;
        string s=encode(g,o);if(best.empty()||s<best)best=s;return;
    }
    A size{};for(int i=0;i<n;i++)size[c[i]]++;
    int s=-1;
    for(int i=0;i<nc;i++)if(size[i]>1&&(s<0||size[i]<size[s]))s=i;
    unsigned tried=0;
    for(int i=0;i<n;i++)if(c[i]==s){
        bool twin=false;
        for(unsigned t=tried;t;t&=t-1){int j=lo(t);
            if(!((g[i]^g[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}
        }
        if(twin)continue;tried|=1u<<i;A d=c;
        for(int j=0;j<n;j++)d[j]+=(c[j]>s||(c[j]==s&&j!=i));
        canon_rec(g,d,nc+1,best);
    }
}
string canon(const G& g){string s;canon_rec(g,A{},1,s);return s;}
vector<E> edges(const G& g){
    vector<E> es;
    for(int i=0;i<n;i++)for(unsigned t=g[i]&~((2u<<i)-1);t;t&=t-1)es.push_back({i,lo(t)});
    return es;
}
struct Five{
    vector<E> es;
    vector<array<int,3>> triples;
    static int diff(int a,int b){return !b?0:((b&(b-1))?a:(a&~b));}
    bool solve(A& d){
        for(;;){
            bool changed=false;
            for(auto [u,v]:es){
                int a=diff(d[u],d[v]),b=diff(d[v],d[u]);if(!a||!b)return false;
                changed|=(a!=d[u]||b!=d[v]);d[u]=a;d[v]=b;
            }
            for(auto q:triples){
                int a[3]={d[q[0]],d[q[1]],d[q[2]]},s[3]={};
                for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3,e=a[j]&a[k];
                    int p=diff(e,a[i]);s[j]|=p;s[k]|=p;s[i]|=diff(a[i],e);}
                for(int i=0;i<3;i++){if(!s[i])return false;changed|=s[i]!=d[q[i]];d[q[i]]=s[i];}
            }
            if(!changed)break;
        }
        int v=-1;
        for(int i=0;i<n;i++)if(pc(d[i])>1&&(v<0||pc(d[i])<pc(d[v])))v=i;
        if(v<0)return true;
        for(unsigned t=d[v];t;t&=t-1){A e=d;e[v]=t&-t;if(solve(e)){d=e;return true;}}
        return false;
    }
    string run(const G& g){
        es=edges(g);A d{};d.fill(31);int p=0;
        for(int i=0;i<n;i++){
            array<int,3> q{};int j=0;
            for(unsigned t=g[i];t;t&=t-1)q[j++]=lo(t);
            if(j==2){q[j++]=n+p;d[i]=1;d[n+p]=1<<(p+1);es.push_back({i,n+p});p++;}
            assert(j==3);triples.push_back(q);
        }
        assert(p==4);if(!solve(d))return "";
        string s;for(int i=0;i<n;i++)s+=char('0'+lo(d[i]));return s;
    }
};
using Row=array<uint64_t,4>;
using Mask=array<uint64_t,14>;
using Quad=array<int,4>;
vector<int> words,patterns;
int idx[65536],shifted[24][868];
Row products[65536],full[256],rows[256];
int port[4],pn[4][2],ord[16],pos[16],col[16],earlier[16],fixed;
vector<E> constraints[16];
Quad unpack(int w){
    Quad q{};for(int j=3;j>=0;j--){q[j]=w&3;w>>=2;}return q;
}
int norm(int w){
    int names[4]={-1,-1,-1,-1},next=0,v=0;
    for(int j=14;j>=0;j-=2){int c=(w>>j)&3;if(names[c]<0)names[c]=next++;v=4*v+names[c];}
    return v;
}
void init(){
    fill(idx,idx+65536,-1);
    for(int p=0;p<256;p++){
        auto a=unpack(p);if((norm(p<<8)>>8)!=p)continue;
        words.push_back(p);
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(a[j]==b[j])ok=false;
            if(!ok)continue;
            full[p][e/64]|=uint64_t(1)<<(e%64);
            int w=256*p+e;if(norm(w)==w){idx[w]=patterns.size();patterns.push_back(w);}
        }
    }
    assert(patterns.size()==868&&words.size()==15);
    for(int m=0;m<65536;m++){
        bool valid=true;for(int j=0;j<4;j++)if(pc((m>>(4*j))&15)!=2)valid=false;
        if(!valid)continue;
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(!(m&(1<<(4*j+b[j]))))ok=false;
            if(ok)products[m][e/64]|=uint64_t(1)<<(e%64);
        }
    }
    Quad perm{0,1,2,3};int t=0;
    do{
        for(int k=0;k<868;k++){
            int w=patterns[k],v=0;auto a=unpack(w>>8),b=unpack(w&255);
            for(int j:perm)v=4*v+a[j];for(int j:perm)v=4*v+b[j];
            shifted[t][k]=idx[norm(v)];assert(shifted[t][k]>=0);
        }
        t++;
    }while(next_permutation(perm.begin(),perm.end()));
}
bool enumerate4(int d){
    if(d==n){
        int m=0;
        for(int j=0;j<4;j++){
            int a=col[pn[j][0]],b=col[pn[j][1]],p=col[port[j]];
            m|=(a==b?(15&~(a|p)):(a|b))<<(4*j);
        }
        Row& r=rows[fixed];for(int j=0;j<4;j++)r[j]|=products[m][j];return r==full[fixed];
    }
    int v=ord[d],dom=d<4?col[v]:15;
    for(unsigned t=earlier[d];t;t&=t-1)dom&=~col[lo(t)];
    for(auto q:constraints[d]){int a=col[q[0]],b=col[q[1]];dom&=a==b?~a:(a|b);}
    for(;dom;dom&=dom-1){col[v]=dom&-dom;if(enumerate4(d+1))return true;}
    return false;
}
Mask four(const G& g){
    int p=0;vector<array<int,3>> tr;
    for(int i=0;i<n;i++){
        unsigned a=g[i];int x=lo(a);a&=a-1;int y=lo(a);a&=a-1;
        if(!a){port[p]=i;pn[p][0]=x;pn[p][1]=y;p++;}else tr.push_back({x,y,lo(a)});
    }
    assert(p==4);unsigned used=0;
    for(int d=0;d<n;d++){
        int v=-1;
        if(d<4)v=port[d];else{
            int best=-1;
            for(int u=0;u<n;u++)if(!(used>>u&1)){
                int score=8*pc(g[u]&used);
                for(auto q:tr)if(u==q[0]||u==q[1]||u==q[2]){
                    int done=pc(used&((1u<<q[0])|(1u<<q[1])|(1u<<q[2])));
                    score+=done==2?10:done;
                }
                if(score>best){best=score;v=u;}
            }
        }
        ord[d]=v;pos[v]=d;earlier[d]=g[v]&used;used|=1u<<v;constraints[d].clear();
    }
    for(auto q:tr){
        sort(q.begin(),q.end(),[](int a,int b){return pos[a]<pos[b];});
        constraints[pos[q[2]]].push_back({q[0],q[1]});
    }
    for(int w:words){
        fixed=w;auto a=unpack(w);for(int j=0;j<4;j++)col[port[j]]=1<<a[j];
        rows[w]={};enumerate4(0);
    }
    Mask r{};for(int k=0;k<868;k++){int w=patterns[k],e=w%256;
        if((rows[w>>8][e/64]>>(e%64))&1)r[k/64]|=uint64_t(1)<<(k%64);}
    return r;
}
int size_of(const Mask& m){int z=0;for(auto a:m)z+=__builtin_popcountll(a);return z;}
Mask permute(const Mask& m,int t){
    Mask b{};for(int k=0;k<868;k++)if((m[k/64]>>(k%64))&1){
        int i=shifted[t][k];b[i/64]|=uint64_t(1)<<(i%64);
    }return b;
}
bool subset(const Mask& m,const Mask& r){
    for(int j=0;j<14;j++)if(m[j]&~r[j])return false;return true;
}
struct Item{int z;Mask r;string code,w;};
int main(){
    init();vector<Item> items;int expected[]={1,2,5,19,85,509},expectgood[]={0,0,3,28,517,7760};
    for(n=4;n<=14;n+=2){
        G first{};for(int i=0;i<n;i++)flip(first,i,(i+1)%n);
        for(int i=0;i<n/2;i++)flip(first,i,i+n/2);
        vector<string> todo{canon(first)};set<string> seen{todo[0]},gad;
        for(size_t h=0;h<todo.size();h++){
            G g=decode(todo[h]);auto ed=edges(g);
            for(size_t i=0;i<ed.size();i++)for(size_t j=0;j<i;j++){
                auto [a,b]=ed[i];auto [c,d]=ed[j];if(a==c||a==d||b==c||b==d)continue;
                G cut=g;flip(cut,a,b);flip(cut,c,d);unsigned pp=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
                if(!((cut[a]|cut[b]|cut[c]|cut[d])&pp)&&connected(cut))gad.insert(canon(cut));
                for(int f=0;f<2;f++,swap(c,d)){
                    if(((cut[a]>>c)&1)||((cut[b]>>d)&1))continue;
                    G sw=cut;flip(sw,a,c);flip(sw,b,d);if(!connected(sw))continue;
                    string s=canon(sw);if(seen.insert(s).second)todo.push_back(s);
                }
            }
        }
        assert(todo.size()==expected[(n-4)/2]);int keep=0;set<Mask> distinct;map<int,int> hist;
        for(const string& s:gad){
            G g=decode(s);string w=Five{}.run(g);if(w.empty())continue;
            keep++;Mask r=four(g);int z=size_of(r);hist[z]++;
            if(distinct.insert(r).second)items.push_back({z,r,s,w});
        }
        assert(keep==expectgood[(n-4)/2]);
        cout<<"n "<<n<<" cuts "<<gad.size()<<" good "<<keep<<" distinct_ordered "<<distinct.size();
        if(!hist.empty())cout<<" size_range "<<hist.begin()->first<<" "<<hist.rbegin()->first;
        cout<<endl;
    }
    sort(items.begin(),items.end(),[](const Item& a,const Item& b){
        return a.z!=b.z?a.z<b.z:a.code<b.code;
    });
    vector<Mask> minima;vector<Item> reps;Mask common{};common.fill(~uint64_t(0));
    for(auto& x:items){
        bool dominated=false;
        for(auto& m:minima)if(subset(m,x.r)){dominated=true;break;}
        if(dominated)continue;
        reps.push_back(x);set<Mask> orbit;
        for(int t=0;t<24;t++)orbit.insert(permute(x.r,t));
        for(auto& a:orbit){minima.push_back(a);for(int j=0;j<14;j++)common[j]&=a[j];}
    }
    cout<<"minimal orbit representatives "<<reps.size()<<" minimal ordered "<<minima.size()
        <<" all-orders intersection "<<size_of(common)<<endl;
    ofstream out("minimal.txt");
    for(auto& x:reps)out<<x.code<<" "<<x.w<<" "<<x.z<<"\n";
    cout<<"common words:";
    for(int k=0;k<868;k++)if((common[k/64]>>(k%64))&1){
        cout<<' ';for(int j=14;j>=0;j-=2)cout<<((patterns[k]>>j)&3);
    }cout<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="k5census_") as d:
    w = Path(d)
    (w/"main.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc,"-std=c++17","-O3","main.cpp","-o","main"],cwd=w,check=True)
    subprocess.run([str(w/"main")],cwd=w,check=True,timeout=275)
    data = (w/"minimal.txt").read_bytes().splitlines()
    out = []
    for l in data:
        s, c, size = l.split()
        g = nx.from_graph6_bytes(s); c = tuple(x-48 for x in c)
        ports = sorted(u for u in g if g.degree(u)==2)
        assert len(ports)==4 and nx.is_connected(g) and all(c[u]==0 for u in ports)
        assert all(c[u]!=c[v] for u,v in g.edges)
        for u in g:
            t = {c[v] for v in g[u]}
            if u in ports: t.add(ports.index(u)+1)
            assert len(t)==2
        out.append((s.decode(),int(size)))
    print("Representative graph6 strings with relation sizes (all port permutations implicit):",repr(out),flush=True)
```

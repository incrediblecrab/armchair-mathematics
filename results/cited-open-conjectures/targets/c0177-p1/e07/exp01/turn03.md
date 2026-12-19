```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
using G=array<U,16>;
using P=vector<U>;
int fst(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
void edge(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string enc(const G&g,const vector<int>&v){
    string s(1,char(63+v.size()));int z=0,k=0;
    for(int j=1;j<(int)v.size();j++)for(int i=0;i<j;i++){
        z=2*z+((g[v[j]]>>v[i])&1);if(++k==6){s+=char(63+z);z=k=0;}
    }
    if(k)s+=char(63+(z<<(6-k)));return s;
}
G dec(const string&s){
    G g{};int n=s[0]-63,k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if((s[1+k/6]-63)>>(5-k%6)&1)edge(g,i,j);
    return g;
}
string visit(const G&g,P p){
    for(size_t j=0;j<p.size();j++){
        U splitter=p[j];bool split=false;P q;
        for(U c:p){
            if(!(c&(c-1))){q.push_back(c);continue;}
            U a[4]={};for(U z=c;z;z&=z-1)a[pop(g[fst(z)]&splitter)]|=z&-z;
            int k=0;for(U h:a)if(h){q.push_back(h);++k;}split|=k>1;
        }
        if(split){p.swap(q);j=size_t(-1);}
    }
    int b=-1;
    for(int i=0;i<(int)p.size();i++)if(pop(p[i])>1 && (b<0 || pop(p[i])<pop(p[b])))b=i;
    if(b<0){vector<int> v;for(U a:p)v.push_back(fst(a));return enc(g,v);}
    U done=0;string best;
    for(U z=p[b];z;z&=z-1){
        U a=z&-z;int v=fst(a);bool skip=false;
        for(U t=done;t;t&=t-1)if(!((g[fst(t)]^g[v])&~(a|(t&-t)))){skip=true;break;}
        if(skip)continue;
        done|=a;auto q=p;q[b]^=a;q.insert(q.begin()+b,a);
        string s=visit(g,q);if(best.empty()||s<best)best=s;
    }
    return best;
}
string canon(const G&g,int n){
    map<array<int,6>,U> groups;
    for(int i=0;i<n;i++){
        U seen=1u<<i,l=seen;array<int,6> key{};
        for(int r=0;r<3;r++){
            U t=0;for(U z=l;z;z&=z-1)t|=g[fst(z)];
            l=t&~seen;seen|=l;int e=0;
            for(U z=l;z;z&=z-1)e+=pop(g[fst(z)]&l);
            key[2*r]=pop(l);key[2*r+1]=e;
        }
        groups[key]|=1u<<i;
    }
    P p;for(auto kv:groups)p.push_back(kv.second);
    return visit(g,p);
}
void grow(vector<set<string>>&base,int n,int N){
    for(auto&s:base[n]){
        G g=dec(s);vector<pair<int,int>> es;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)es.emplace_back(i,j);
        for(int i=0;i<(int)es.size();i++){
            auto [a,b]=es[i];
            for(int j=0;j<i;j++){
                auto [c,d]=es[j];G h=g;
                edge(h,a,b);edge(h,c,d);edge(h,a,n);edge(h,b,n);edge(h,c,n+1);edge(h,d,n+1);edge(h,n,n+1);
                base[n+2].insert(canon(h,n+2));
            }
            if(n+4<=N){
                G h=g;edge(h,a,b);edge(h,a,n);edge(h,b,n+1);
                for(int t=n;t<n+2;t++){edge(h,t,n+2);edge(h,t,n+3);}
                edge(h,n+2,n+3);base[n+4].insert(canon(h,n+4));
            }
            if(n+6<=N){
                G h=g;edge(h,a,b);edge(h,a,n);edge(h,b,n);edge(h,n,n+1);
                edge(h,n+1,n+2);edge(h,n+1,n+3);
                for(int x=n+2;x<n+6;x++)for(int y=n+2;y<x;y++)
                    if(x!=n+3||y!=n+2)edge(h,x,y);
                base[n+6].insert(canon(h,n+6));
            }
        }
    }
}
U adj(const G&g,U s){U t=0;for(;s;s&=s-1)t|=g[fst(s)];return t;}
void packs(const G&ball,U av,U used,P&out){
    out.push_back(used);
    while(av){U b=av&-av;av^=b;packs(ball,av&~ball[fst(b)],used|b,out);}
}
int ok[8][8],sup[8],per[6][8];
U table(const G&g,int n){
    U full=(1u<<n)-1;
    G b2{},b3{};
    for(int i=0;i<n;i++){
        b2[i]=(1u<<i)|g[i]|adj(g,g[i]);b3[i]=b2[i]|adj(g,b2[i]);
    }
    P cs,ds;packs(b2,full^7,0,cs);packs(b3,full^7,0,ds);
    U tab=0;
    for(U d:ds){
        int near=adj(g,d)&7;
        for(U c:cs)if(!(c&d)){
            U rem=full^c^d;int signs=15;
            while(rem && signs){
                U l=rem&-rem,side[2]={},s=0;
                while(l){
                    side[s]|=l;rem^=l;U t=adj(g,l);
                    if(t&side[s]){signs=0;break;}l=t&rem;s^=1;
                }
                signs&=ok[side[0]&7][side[1]&7];
            }
            for(int p=0;p<4;p++)if(signs>>p&1)tab|=U(sup[near])<<(8*p);
        }
    }
    return tab;
}
U oriented(U t,int k){
    U z=0;for(;t;t&=t-1){
        int i=fst(t),s=per[k][2*(i/8)],near=per[k][i%8];
        if(s&1)s^=7;z|=1u<<(8*(s/2)+near);
    }
    return z;
}
int main(){
    for(int x=0;x<8;x++)for(int y=0;y<8;y++){
        if((x&y)==x)sup[x]|=1<<y;
        for(int p=0;p<4;p++){
            int b=2*p;
            if((!(x&b)&&!(y&~b))||(!(y&b)&&!(x&~b)))ok[x][y]|=1<<p;
        }
    }
    array<int,3> perm={0,1,2};int k=0;
    do{
        for(int m=0;m<8;m++)for(int j=0;j<3;j++)per[k][m]|=((m>>perm[j])&1)<<j;
        ++k;
    }while(next_permutation(perm.begin(),perm.end()));
    const int N=16;vector<set<string>> base(N+1);G g0{};
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)edge(g0,i,j);
    base[4].insert(canon(g0,4));map<U,string> types;
    for(int n=4;n<=N;n+=2){
        if(n<N)grow(base,n,N);
        int roots=0,dis=0;
        for(auto&s:base[n]){
            G g=dec(s);
            for(int v=0;v<n;v++){
                U ports=g[v];if(adj(g,ports)&ports)continue;
                vector<int>a;for(U z=ports;z;z&=z-1)a.push_back(fst(z));
                for(int j=0;j<n;j++)if(j!=v && !(ports>>j&1))a.push_back(j);
                G h{};for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)if(g[a[i]]>>a[j]&1)edge(h,i,j);
                U seen=1,t;while((t=seen|adj(h,seen))!=seen)seen=t;
                if(pop(seen)!=n-1){++dis;continue;}
                ++roots;U tab=table(h,n-1);
                for(int j=0;j<6;j++){
                    U t=oriented(tab,j);
                    if(!types.count(t))types[t]=s+" "+to_string(v)+" "+to_string(j);
                }
            }
        }
        cout<<"n "<<n<<" bases "<<base[n].size()<<" eligible connected roots "<<roots
            <<" eligible except disconnected "<<dis<<" cumulative oriented low types "<<types.size()<<endl;
    }
    int ct=0;
    for(auto &[t,rep]:types){
        bool minimal=true;
        for(auto &[z,_]:types)if(z!=t && (z&t)==z){minimal=false;break;}
        if(minimal){++ct;cout<<"MIN "<<t<<" "<<rep<<endl;}
    }
    cout<<"minimal oriented low tables "<<ct<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="port-census-") as tmp:
    p=Path(tmp)
    (p/"x.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","x.cpp","-o","x"],cwd=p,check=True)
    try:
        r=subprocess.run(["./x"],cwd=p,capture_output=True,text=True,timeout=269,check=True)
        print(r.stdout, end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode())
        print("Time limit; only completed order lines count.")
```

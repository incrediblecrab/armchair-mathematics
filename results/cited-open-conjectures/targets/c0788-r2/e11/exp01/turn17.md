```python
from pathlib import Path
import tempfile, subprocess

# Complete the joins for the pure seven-point row, including the large
# ones. Compress each pair of parity cells to exact projected sum masks.
# Mark a projected sum "full" only when a cell used by that selection
# supplies the entire horizontal C9 fiber. All comparisons are integral.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using W=unsigned long long;
using I=long long;
W unit(int t){return 1ULL<<(4*t);}
int at(W w,int t){return (w>>(4*t))&15;}
int last(W w){return w?(63-__builtin_clzll(w))/4:0;}
int label(int a,int b){return 5*(a+b)%9;}
bool contained(W p,W q){
    for(int t=0;t<9;++t)if(at(p,t)>at(q,t))return false;
    return true;
}
bool cap(W p,W q){
    for(int t=0;t<9;++t)if(at(p,t)+at(q,t)>7)return false;
    return true;
}
using Vec=vector<W>;
unordered_map<W,Vec> tab[31];
Vec bad;
unsigned rot(unsigned m,int t){return ((m<<t)&511)|(m>>(9-t));}
void exceptions(int t,int rem,W w,array<unsigned,9>d){
    if(!rem){bad.push_back(w);return;}
    if(t==9)return;
    for(int a=0;a<=rem;++a){
        exceptions(t+1,rem-a,w+a*unit(t),d);
        for(int k=8;k;--k)d[k]|=rot(d[k-1],t);
        if((d[7]|d[8])&1)break;
    }
}
bool has(int s,W w,W e){
    auto it=tab[s].find(w);
    return it!=tab[s].end() && binary_search(it->second.begin(),it->second.end(),e);
}
void cells(int b){
    for(auto &m:tab)m.clear();
    sort(bad.begin(),bad.end());tab[0][0]=bad;
    for(int s=1;s<=min(2*b+1,30);++s){
        auto &out=tab[s];
        if(s&1){
            for(auto &[w,E]:tab[s-1])for(int j=last(w);j<9;++j){
                if(at(w,j)==7)continue;
                W h=w+unit(j);Vec ok;
                for(W e:E){
                    bool good=true;
                    for(int t=0;t<j && good;++t)if(at(w,t))good=has(s-1,h-unit(t),e);
                    if(good)ok.push_back(e);
                }
                if(!ok.empty())out.emplace(h,move(ok));
            }
        }else{
            for(auto &[w,E]:tab[s-2])for(int j=last(w);j<9;++j){
                if(at(w,j)==7)continue;
                W a=w+unit(j);
                for(int l=j;l<9;++l){
                    if(at(a,l)==7)continue;
                    W h=a+unit(l);int v=label(j,l);Vec ok;
                    for(W e:E)if(at(e,v)){
                        W ext=e-unit(v);bool good=true;
                        for(int t=0;t<j && good;++t)if(at(w,t))
                            good=has(s-2,a-unit(t),ext+unit(label(t,l)));
                        if(good)ok.push_back(ext);
                    }
                    if(!ok.empty())out.emplace(h,move(ok));
                }
            }
        }
    }
}
W canon(W h){
    int prev=-1;W w=0;
    for(int t=0;t<9;++t)for(int j=0;j<at(h,t);++j){
        if(prev<0)prev=t;else{w+=unit(label(prev,t));prev=-1;}
    }
    return w;
}
unsigned conv[512][512],inv[512];
int full[8][8];
void tables(){
    for(int i=0;i<512;++i)for(int j=0;j<512;++j){
        unsigned x=0;
        for(int t=0;t<9;++t)if(i>>t&1)x|=rot(j,t);
        conv[i][j]=x;
    }
    for(int i=0;i<512;++i)for(int t=0;t<9;++t)if(i>>t&1)inv[i]|=1u<<((9-t)%9);
    for(int c=0;c<=7;++c)fill(full[c],full[c]+c+1,1);
    for(unsigned m=0;m<512;++m){
        int c=__builtin_popcount(m);if(c>7)continue;
        unsigned d[8]={1};int n=0;
        for(int t=0;t<9;++t)if(m>>t&1)
            for(int k=++n;k;--k)d[k]|=rot(d[k-1],t);
        for(int k=0;k<=c;++k)full[c][k]&=d[k]==511;
    }
}
struct Single{int n=0;unsigned a[19]{},f[19]{};};
unordered_map<W,Single> memo;
const Single &single(W w){
    auto [it,ins]=memo.try_emplace(w);
    if(!ins)return it->second;
    Single &q=it->second;q.a[0]=1;
    for(int t=0;t<9;++t){
        int c=at(w,t);
        for(int k=min(18,q.n+c);k>0;--k)for(int j=1;j<=min(c,k);++j){
            q.f[k]|=rot(full[c][j]?q.a[k-j]:q.f[k-j],j*t%9);
            q.a[k]|=rot(q.a[k-j],j*t%9);
        }
        q.n+=c;
    }
    return q;
}
using Sig=array<unsigned,20>;
Sig side(W a,W b,bool even){
    auto &x=single(a), &y=single(b);
    unsigned any[19][2]{},flex[19][2]{};
    for(int k=0;k<=min(18,x.n);++k)for(int j=0;j<=min(18-k,y.n);++j){
        int n=k+j,r=j&1;
        any[n][r]|=conv[x.a[k]][y.a[j]];
        flex[n][r]|=conv[x.f[k]][y.a[j]]|conv[x.a[k]][y.f[j]];
    }
    Sig s{};
    for(int l=0;l<=18;l+=2){
        int n=even?18-l:l;
        for(int r=0;r<2;++r){
            unsigned A=0,F=0;
            for(int k=0;k<=min(n,even?7:0);++k){
                A|=any[n-k][r];
                F|=full[7][k]?any[n-k][r]:flex[n-k][r];
            }
            if(!even){A=inv[A];F=inv[F];}
            s[l/2]|=A<<(9*r);s[10+l/2]|=F<<(9*r);
        }
    }
    return s;
}
bool forces(const Sig &a,const Sig &b){
    for(int i:{4,5,3,6,2,7,1,8,0,9})
        if((a[i]&b[10+i]) || (a[10+i]&b[i]))return true;
    return false;
}
using Index=map<pair<int,W>,Vec>;
using Side=map<pair<int,W>,vector<pair<const Vec*,const Vec*>>>;
void choices(const Index &idx,W B,Side& out){
    for(auto &[i,v]:idx)for(auto &[j,w]:idx){
        auto [s,p]=i;auto [t,q]=j;
        if(s+t<=30 && contained(q,B-p))out[{s+t,p+q}].emplace_back(&v,&w);
    }
}
using Pair=pair<W,W>;
using VPair=vector<Pair>;
map<Sig,VPair> grouper(const vector<pair<const Vec*,const Vec*>>& v,bool even){
    map<Sig,VPair> out;
    static const Sig e0=side(0,0,true),o0=side(0,0,false);
    for(auto [x,y]:v)for(W a:*x)for(W b:*y)if(cap(a,b)){
        Sig s=side(a,b,even);
        if(even?forces(s,o0):forces(e0,s))continue;
        out[s].emplace_back(a,b);
    }
    return out;
}
I score(const array<int,18>&h){
    I d[19][18]{};d[0][0]=1;int n=0;
    for(int y=0;y<18;++y)for(int a=0;a<h[y];++a)
        for(int k=min(18,++n);k;--k)for(int r=0;r<18;++r)
            d[k][r]+=d[k-1][(18+r-y)%18];
    I S=0;for(int z=0;z<18;++z)
        S+=d[18][z]*(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
    return S;
}
struct Info{I S;int can;};
map<array<int,18>,Info> info;
map<array<W,4>,I> survivors;
void examine(array<W,4> q,I &neg,I &eq){
    array<int,18> h{};h[0]=7;
    for(int i=0;i<4;++i)for(int t=0;t<9;++t)
        h[t+9*((t%2)!=(i/2))]+=at(q[i],t);
    auto it=info.find(h);
    if(it==info.end()){
        I S=score(h);it=info.emplace(h,Info{S,0}).first;
    }
    I S=it->second.S;
    if(S>0)return;
    if(S<0)++neg;else ++eq;
    // Unit action fixing the marked row, and x -> x+y.
    auto best=q;
    for(int u:{1,2,4,5,7,8})for(int b:{0,1}){
        array<W,4> a{};
        for(int i=0;i<4;++i)for(int t=0;t<9;++t)
            a[i^(b*(i/2))]+=at(q[i],t)*unit(u*t%9);
        best=min(best,a);
    }
    survivors[best]=S;
}
void run(int b){
    bad.clear();array<unsigned,9>d{};d[0]=1;exceptions(0,b,0,d);cells(b);
    map<W,Index> byB;
    for(int s=0;s<=30;++s)for(auto &[w,E]:tab[s]){
        W p=canon(w);for(W e:E)byB[p+e][{s,p}].push_back(w);
    }
    I raw=0,screened=0,sigpairs=0,alive=0,negative=0,equal=0;
    for(auto &[B,idx]:byB){
        Index even;
        for(auto &[key,v]:idx){
            Vec vv;for(W w:v)if(!at(w,0))vv.push_back(w);
            if(!vv.empty())even[key]=move(vv);
        }
        Side E,O;choices(even,B,E);choices(idx,B,O);
        for(auto &[key,V]:E){
            auto [s,p]=key;auto it=O.find({30-s,B-p});if(it==O.end())continue;
            I ne=0,no=0;
            for(auto [x,y]:V)ne+=(I)x->size()*y->size();
            for(auto [x,y]:it->second)no+=(I)x->size()*y->size();
            raw+=ne*no;
            auto e=grouper(V,true);if(e.empty())continue;
            auto o=grouper(it->second,false);
            for(auto &[a,ea]:e)for(auto &[z,oz]:o){
                I w=(I)ea.size()*oz.size();screened+=w;++sigpairs;
                if(forces(a,z))continue;
                alive+=w;
                for(auto [i,j]:ea)for(auto [k,l]:oz)examine({i,j,k,l},negative,equal);
            }
        }
    }
    printf("b=%d raw=%lld after caps and one-side tests=%lld tested signature pairs=%lld "
           "after joint full-cell test=%lld S<0=%lld S=0=%lld cumulative normalized survivors=%zu\n",
           b,raw,screened,sigpairs,alive,negative,equal,survivors.size());
    assert(raw==(b==13?363576410LL:b==14?2252026467LL:387569466LL));
    fflush(stdout);
}
int main(){
    tables();for(int b:{13,14,15})run(b);
    int n=0;for(auto [q,S]:survivors)if(n++<15)
        printf("S=%lld parity cells (hex counts at y mod9): %llx %llx %llx %llx\n",
               S,q[0],q[1],q[2],q[3]);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"fullcells"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```

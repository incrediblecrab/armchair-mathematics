```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

L = [tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
M = [f for f in L if f not in [(0,8,9),(7,8,9)]]
assert all(any(v in f for f in M) for v in range(8))
N = [{u for f in L if v in f for u in f if u!=v} for v in range(10)]
W = []
for t in product(range(4), repeat=7):
    w = (0,)+t
    if tuple(dict.fromkeys(w)) != tuple(range(max(w)+1)):
        continue
    for extra in product(range(4), repeat=2):
        c = w+extra
        if all(len({c[u] for u in f})==3 for f in M) and all(
            any(v in f for f in M) or len({c[u] for u in N[v]})>=min(3,len(N[v]))
            for v in (8,9)):
            W.append(w)
            break
assert len(W)==32
forbid = sorted({tuple(sorted(e)) for f in L for e in combinations(f,2)
                 if max(e)<8 and abs(e[0]-e[1])!=1})

# Root at 01. Intervals follow 1,2,...,7,private*,0, never crossing 01.
# The special sector D is the entire far side of hk plus the two hk-faces.
# Z is the same sector restricted to >=2 far-side sectors. A lone D can
# be capped by the triangle hAB only if it is Z (no duplicate AB).
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t;
struct Row {int s; U w;};
struct Table {
    array<vector<Row>,64> r;
    array<U,64> any{};
    U all=0;
};
struct Recipe {char op; int a,b,m,i,j;};
struct Rule {char op; int a,b,flags;};
const string names="ENSC DZTQ"; // use explicit type indices below
enum {E,N,S,C,D,Z,T,Q,K};
const char* kn="ENSCDZTQ";
const int lab[]={1,2,3,4,5,6,7,8,0};
bool forb[9][9]{}, checkmode=false;
int cap[16];
U word[9][4]{};
int key(int k,int i,int j){return k*81+i*9+j;}
bool interval(int i,int j){return i<j||(i==7&&j==7);}
bool unit(int i,int j){return j==i+1||(i==6&&j==8)||(i==7&&j==7);}
int col(int a,int b,int h=0){return a+4*b+16*h;}
int sig(int a,int b,int h=0){return a+16*b+256*h;}
U tmp[64][4096]{};
array<vector<int>,64> used;
void add(int c,int s,U w){
    if(w){if(!tmp[c][s])used[c].push_back(s);tmp[c][s]|=w;}
}
Table out;
void finish(){
    out.all=0;out.any.fill(0);
    for(int c=0;c<64;c++){
        auto &q=used[c];auto &r=out.r[c];r.clear();
        sort(q.rbegin(),q.rend());
        for(int s:q){
            U w=tmp[c][s];tmp[c][s]=0;
            for(auto p:r) if((s&p.s)==s && !(w &= ~p.w))break;
            if(w){r.push_back({s,w});out.any[c]|=w;}
        }
        out.all|=out.any[c];q.clear();
    }
}
bool sub(const Table &a,const Table &b){
    if(a.all&~b.all)return false;
    for(int i=0;i<64;i++)if(a.any[i]&~b.any[i])return false;
    for(int i=0;i<64;i++)for(auto p:a.r[i]){
        U w=p.w;
        for(auto q:b.r[i]){
            if(q.s<p.s)break;
            if((p.s&q.s)==p.s && !(w &= ~q.w))break;
        }
        if(w)return false;
    }
    return true;
}
vector<unique_ptr<Table>> pool(1);
vector<Recipe> rec(1);
array<vector<int>,K*81> ids;
array<vector<Rule>,K*81> rules;
long long imgs[K]{}, checks[K]{};
bool store(int dest,Recipe re){
    int k=dest/81;
    if(checkmode)++checks[k];else ++imgs[k];
    auto &v=ids[dest];
    for(int id:v)if(sub(*pool[id],out))return false;
    if(checkmode){cerr<<"UNCOVERED "<<dest<<endl;exit(2);}
    auto it=remove_if(v.begin(),v.end(),[&](int id){
        if(!sub(out,*pool[id]))return false;
        pool[id].reset();return true;
    });
    v.erase(it,v.end());
    v.push_back((int)pool.size());
    pool.push_back(make_unique<Table>(move(out)));
    rec.push_back(re);
    return true;
}
void edge(int i,int j){
    int A=lab[i],B=lab[j];
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)
        add(col(a,b),sig(A==8?1<<b:15,B==8?1<<a:15),word[A][a]&word[B][b]);
}
void poly(const Table& l,const Table& r,int mark,bool ear){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
        if(mark&&(a==b||b==c||a==c))continue;
        int i=col(a,b),j=col(b,c);
        if(!(l.any[i]&r.any[j]))continue;
        for(auto p:l.r[i])for(auto q:r.r[j]){
            U w=p.w&q.w;if(!w)continue;
            int m=(p.s>>4&15)|(q.s&15);
            if(!mark && __builtin_popcount((unsigned)m)<(ear?2:3))continue;
            add(col(a,c),sig(mark?15:cap[(p.s&15)|(1<<c)],
                             mark?15:cap[(q.s>>4&15)|(1<<a)]),w);
        }
    }
}
void sector(const Table& l,int mark){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int h=0;h<4;h++){
        if(mark&&(a==b||a==h||b==h))continue;
        for(auto p:l.r[col(a,b)])
            add(col(a,b,h),sig(mark?15:cap[(p.s&15)|(1<<h)],
                               mark?15:cap[(p.s>>4&15)|(1<<h)],
                               mark?15:((1<<a)|(1<<b))),p.w);
    }
}
void chain(const Table& l,const Table& r){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int h=0;h<4;h++){
        int i=col(a,b,h),j=col(b,c,h);
        if(!(l.any[i]&r.any[j]))continue;
        for(auto p:l.r[i])for(auto q:r.r[j]){
            U w=p.w&q.w;if(!w||cap[(p.s>>4&15)|(q.s&15)]!=15)continue;
            add(col(a,c,h),sig(p.s&15,q.s>>4&15,cap[(p.s>>8)|(q.s>>8)]),w);
        }
    }
}
// Input ports X,Y,K; add H, its three edges, and independently mark XHK,YHK.
// K now has its full open neighborhood. X,Y,H stay open jointly.
void special(const Table& l,int mark){
    for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int k=0;k<4;k++)for(int h=0;h<4;h++){
        if((mark&1)&&(x==k||x==h||k==h))continue;
        if((mark&2)&&(y==k||y==h||k==h))continue;
        for(auto p:l.r[col(x,y,k)]){
            if(!mark&&cap[(p.s>>8)|(1<<h)]!=15)continue;
            add(col(x,y,h),sig((mark&1)?15:cap[(p.s&15)|(1<<h)],
                               (mark&2)?15:cap[(p.s>>4&15)|(1<<h)],
                               mark?15:cap[(1<<x)|(1<<y)|(1<<k)]),p.w);
        }
    }
}
void capdisk(const Table& l,int mark){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int h=0;h<4;h++){
        if(mark&&(a==b||a==h||b==h))continue;
        for(auto p:l.r[col(a,b,h)]){
            if(!mark&&(p.s>>8)!=15)continue;
            add(col(a,b),sig(mark?15:cap[(p.s&15)|(1<<b)],
                             mark?15:cap[(p.s>>4&15)|(1<<a)]),p.w);
        }
    }
}
void makerules(int i,int j){
    auto put=[&](int k,char op,int a=-1,int b=-1,int flags=0){
        rules[key(k,i,j)].push_back({op,a,b,flags});
    };
    bool legal=!forb[lab[i]][lab[j]];
    if(unit(i,j)&&legal)put(E,'e');
    for(int a:{E,N})put(S,'s',key(a,i,j));
    for(int a:{S,C})put(D,'d',key(a,i,j));
    put(Z,'d',key(C,i,j));
    if(legal)for(int a:{T,Z})put(Q,'f',key(a,i,j));
    for(int b=i;b<=j;b++)if(interval(i,b)&&interval(b,j)){
        for(int a:{E,N})for(int c:{E,N})if(legal)
            put(N,'p',key(a,i,b),key(c,b,j),a==E&&c==E);
        for(int a:{S,C}){
            put(C,'c',key(a,i,b),key(S,b,j));
            put(T,'c',key(a,i,b),key(D,b,j));
        }
        for(int a:{D,T})put(T,'c',key(a,i,b),key(S,b,j));
        for(int a:{E,N})if(legal){
            put(Q,'p',key(a,i,b),key(Q,b,j));
            put(Q,'p',key(Q,i,b),key(a,b,j));
        }
    }
}
void run(int k,int i,int j){
    int dest=key(k,i,j);
    set<tuple<int,int,int>> done;
    bool again;
    do{
        again=false;
        for(int ri=0;ri<(int)rules[dest].size();ri++){
            auto u=rules[dest][ri];
            vector<int> ls=u.a<0?vector<int>{0}:ids[u.a];
            vector<int> rs=u.b<0?vector<int>{0}:ids[u.b];
            for(int l:ls)for(int r:rs){
                if((l&&!pool[l])||(r&&!pool[r]))continue;
                if(!checkmode&&(u.a==dest||u.b==dest)&&!done.emplace(ri,l,r).second)continue;
                int count=u.op=='d'?4:(u.op=='p'||u.op=='s'||u.op=='f')?2:1;
                for(int m=0;m<count;m++){
                    if((l&&!pool[l])||(r&&!pool[r]))break;
                    switch(u.op){
                        case 'e':edge(i,j);break;
                        case 'p':poly(*pool[l],*pool[r],m,u.flags);break;
                        case 's':sector(*pool[l],m);break;
                        case 'c':chain(*pool[l],*pool[r]);break;
                        case 'd':special(*pool[l],m);break;
                        case 'f':capdisk(*pool[l],m);break;
                    }
                    finish();
                    bool changed=store(dest,{u.op,l,r,m,i,j});
                    if(changed)again=true;
                }
            }
        }
        bool cyclic=false;
        for(auto u:rules[dest])if(u.a==dest||u.b==dest)cyclic=true;
        if(!cyclic||checkmode)break;
    }while(again);
}
void expr(int id){
    auto t=rec[id];
    if(t.op=='e'){cout<<"e"<<lab[t.i]<<lab[t.j];return;}
    cout<<t.op<<t.m<<"(";expr(t.a);if(t.b){cout<<",";expr(t.b);}cout<<")";
}
int main(){
    for(int w=0;w<32;w++)for(int v=0;v<8;v++){
        int c;cin>>c;word[v][c]|=U(1)<<w;
    }
    for(int c=0;c<4;c++)word[8][c]=~U(0);
    int nf;cin>>nf;while(nf--){int a,b;cin>>a>>b;forb[a][b]=forb[b][a]=true;}
    for(int m=0;m<16;m++)cap[m]=__builtin_popcount((unsigned)m)>=3?15:m;
    for(int i=0;i<9;i++)for(int j=i;j<9;j++)if(interval(i,j))makerules(i,j);
    auto start=chrono::steady_clock::now();
    for(int pass=0;pass<2;pass++){
        checkmode=pass;
        for(int span=0;span<=8;span++){
            for(int i=0;i+span<9;i++)if(interval(i,i+span))
                for(int k=0;k<K;k++)run(k,i,i+span);
            cout<<(pass?"checked":"built")<<" span "<<span<<" totals";
            for(int k=0;k<K;k++){
                int n=0;for(int u=0;u<81;u++)n+=ids[k*81+u].size();
                cout<<" "<<kn[k]<<":"<<n;
            }
            cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        }
        if(!pass){
            map<int,int> hist;U singles=0;
            auto roots=ids[key(Q,0,8)];
            assert(!roots.empty());
            int best=roots.front();
            for(int id:roots){
                U w=pool[id]->all;int n=__builtin_popcount(w);++hist[n];
                if(n==1)singles|=w;
                if(n<__builtin_popcount(pool[best]->all))best=id;
            }
            cout<<"root histogram";for(auto p:hist)cout<<" "<<p.first<<":"<<p.second;
            cout<<"; singleton word bitset "<<singles<<"; smallest root word bitset "
                <<pool[best]->all<<"; recipe ";expr(best);cout<<endl;
        }
    }
    for(int k=0;k<K;k++)cout<<kn[k]<<" generated "<<imgs[k]<<" final rule images certified "<<checks[k]<<endl;
}
'''
with TemporaryDirectory() as td:
    d = Path(td)
    (d/'run.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(d/'run.cpp'),'-o',str(d/'run')],check=True)
    data = [v for w in W for v in w]+[len(forbid)]+[v for e in forbid for v in e]
    print("left words",len(W),"forbidden chords",forbid,flush=True)
    subprocess.run([str(d/'run')],input=' '.join(map(str,data)),text=True,check=True)
```

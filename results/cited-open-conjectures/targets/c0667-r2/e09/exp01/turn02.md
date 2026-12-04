```python
# Extend the same test to ALL unmarked trees of the two target diameters.
# The unique tree center gives either an unordered pair of rooted halves
# or a center vertex with an unordered multiset of rooted branches.
import os, shutil, subprocess, tempfile
from pathlib import Path
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
#if __has_include(<boost/multiprecision/cpp_int.hpp>)
#include <boost/multiprecision/cpp_int.hpp>
#define BIG 1
#endif
using namespace std;
using U = uint64_t;
using I = int64_t;
const int Q = 1<<18;
const I S = I(1)<<28, SS = S*S;

struct Small {int size,h,id; U code;};
struct Forest {int first,tail; U code;};
struct Node {int child,f; U code;};
vector<Small> sm;
vector<Forest> fs;
vector<int> bysize[10];
vector<Node> nd;
pair<int,int> group_[9][10];
map<U,int> smallid;

void build(){
    fs.push_back({-1,-1,0}); bysize[0].push_back(0);
    sm.push_back({1,0,-1,2});
    for(int s=1;s<=9;++s){
        for(int i=0;i<(int)sm.size();++i){
            auto a=sm[i];
            if(a.size>s) continue;
            for(int tail:bysize[s-a.size]){
                auto f=fs[tail];
                if(f.first>=0){
                    auto b=sm[f.first];
                    if(make_pair(a.h,a.code)<make_pair(b.h,b.code)) continue;
                }
                bysize[s].push_back(fs.size());
                fs.push_back({i,tail,(a.code<<(2*(s-a.size)))|f.code});
            }
        }
        if(s<9) for(int fi:bysize[s]){
            auto f=fs[fi];
            sm.push_back({1+s,1+sm[f.first].h,-1,
                         (U(1)<<(2*s+1))|(f.code<<1)});
        }
    }
    for(int i=0;i<(int)sm.size();++i) smallid[sm[i].code]=i;
    sm[0].id=0;
    nd.push_back({-1,0,2}); group_[0][0]={0,1};
    for(int h=1;h<=8;++h) for(int b=0;b<=9;++b){
        int start=nd.size(), size=1+h+b;
        for(int s=0;s<=b;++s) for(int fi:bysize[s]){
            auto f=fs[fi];
            int fh=f.first<0 ? -1 : sm[f.first].h;
            if(fh>=h) continue;
            auto [l,r]=group_[h-1][b-s];
            for(int j=l;j<r;++j){
                U c=nd[j].code;
                // Select the largest (height,code) child as the path child.
                if(fh==h-1 && sm[f.first].code>c) continue;
                U nc=(U(1)<<(2*size-1))|(c<<(2*s+1))|(f.code<<1);
                if(size<=9){
                    auto &v=sm[smallid.at(nc)];
                    assert(v.id<0);
                    v.id=nd.size();
                }
                nd.push_back({j,fi,nc});
            }
        }
        group_[h][b]={start,(int)nd.size()};
    }
    for(auto v:sm) assert(v.id>=0);
}

// Outward INTEGER enclosures in units 1/S for inverse Schur pivots of
// (p/Q)I-A. Every certified pivot sign is thus an exact inertia decision.
struct V {I l,u; int neg;};
struct Cache {V v; int p;};
vector<Cache> nc,fc;
V nv(int,int);
V plusv(V a,V b){
    if(a.neg<0 || b.neg<0) return {0,0,-1};
    return {a.l+b.l,a.u+b.u,a.neg+b.neg};
}
V fv(int f,int p){
    if(!f) return {0,0,0};
    auto &e=fc[f];
    if(e.p!=p){
        auto a=fs[f];
        e.v=plusv(nv(sm[a.first].id,p),fv(a.tail,p)); e.p=p;
    }
    return e.v;
}
V below(int x,int p){
    auto a=nd[x];
    V v=fv(a.f,p);
    return a.child<0 ? v : plusv(v,nv(a.child,p));
}
V nv(int x,int p){
    auto &e=nc[x];
    if(e.p==p) return e.v;
    V v=below(x,p);
    I t=I(p)*(S/Q), lo=t-v.u, hi=t-v.l;
    if(v.neg<0 || (lo<=0 && hi>=0)) e.v={0,0,-1};
    else {
        I l=hi>0 ? SS/hi : -((SS-hi-1)/(-hi));
        I u=lo>0 ? (SS+lo-1)/lo : -(SS/(-lo));
        e.v={l,u,v.neg+(hi<0)};
    }
    e.p=p; return e.v;
}

struct Pair {int x,y;};
int n,centerf,width;
long long total,excluded,rest,exactfallback;
#ifdef BIG
using boost::multiprecision::cpp_int;
struct Det {cpp_int a,b; int below;};
int negatives(const Det &v){return v.below+((v.a<0)!=(v.b<0));}
void absorb(Det &v,const Det &u){
    v.a=v.a*u.a-I(Q)*Q*v.b*u.b;
    v.b*=u.a; v.below+=negatives(u);
}
Det detnode(int x,int p){
    auto a=nd[x]; Det v{p,1,0};
    if(a.child>=0) absorb(v,detnode(a.child,p));
    for(int f=a.f;f;f=fs[f].tail)
        absorb(v,detnode(sm[fs[f].first].id,p));
    return v;
}
int exactcount(Pair a,int p){
    Det v{p,1,0};
    if(n==27) v=detnode(a.x,p);
    else{
        absorb(v,detnode(a.x,p));
        for(int f=centerf;f;f=fs[f].tail)
            absorb(v,detnode(sm[fs[f].first].id,p));
    }
    absorb(v,detnode(a.y,p));
    return negatives(v);
}
#endif
int countabove(Pair a,int p){
    V t=n==27 ? below(a.x,p) : plusv(nv(a.x,p),fv(centerf,p));
    t=plusv(t,nv(a.y,p));
    I z=I(p)*(S/Q);
    if(t.neg>=0){
        if(z>t.u) return t.neg;
        if(z<t.l) return t.neg+1;
    }
    ++exactfallback;
#ifdef BIG
    return exactcount(a,p);
#else
    return -1;
#endif
}
void retain(Pair a){
    ++rest;
    cout<<"R "<<n<<" "<<nd[a.x].code<<" "<<nd[a.y].code<<" "
        <<fs[centerf].code<<"\n";
}
void screen(const vector<Pair> &input,int l,int r){
    if(input.empty()) return;
    if(r-l<=4){for(auto a:input) retain(a); return;}
    int p=((l+r)/2)|1;
    vector<Pair> left,right,one,again;
    for(auto a:input){
        int k=countabove(a,p);
        if(k<0) retain(a);
        else if(k==0) left.push_back(a);
        else if(k==1) one.push_back(a);
        else right.push_back(a);
    }
    for(auto a:one){
        if(countabove(a,p+width)==1) ++excluded;
        else again.push_back(a);
    }
    for(auto a:again){
        if(countabove(a,p-width)==1) ++excluded;
        else retain(a);
    }
    screen(left,l,p); screen(right,p,r);
}
int main(){
    build(); nc.resize(nd.size()); fc.resize(fs.size());
    for(n=27;n<=28;++n){
        width=n==27 ? 16 : 8;
        total=excluded=rest=exactfallback=0;
        for(int s=0;s<=(n==27?0:9);++s) for(int f:bysize[s]){
            centerf=f;
            for(int b=0;b<=(9-s)/2;++b){
                int c=9-s-b;
                auto [xl,xr]=group_[8][b]; auto [yl,yr]=group_[8][c];
                vector<Pair> buf;
                auto flush=[&](){
                    total+=buf.size();
                    screen(buf,Q/32+1,6*Q+Q/32+1);
                    buf.clear();
                };
                for(int x=xl;x<xr;++x) for(int y=yl;y<yr;++y){
                    if(b==c && x>y) continue;
                    if(f && sm[fs[f].first].h==8 &&
                       min(nd[x].code,nd[y].code)<sm[fs[f].first].code) continue;
                    buf.push_back({x,y});
                    if(buf.size()==65536) flush();
                }
                flush();
            }
        }
        assert(total==excluded+rest);
        cout<<"T "<<n<<" "<<total<<" "<<excluded<<" "<<rest<<" "
            <<exactfallback<<" "<<width<<" "<<Q<<"\n";
    }
}
'''

def run():
    cc = shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No native C++ compiler; use vectorized Python for the extension.")
        return
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)
        (path/"c.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O2",str(path/"c.cpp"),"-o",str(path/"c")],
                       check=True)
        out = subprocess.check_output([str(path/"c")], text=True)
    D = 1 << 46
    def readforest(code, parent, par):
        if not code:
            return
        stack = [parent]
        for c in bin(code)[2:]:
            if c == "1":
                par.append(stack[-1])
                stack.append(len(par)-1)
            else:
                stack.pop()
        assert stack == [parent]
    def above(par,p):
        a,b = [p]*len(par),[1]*len(par)
        k = 0
        for i in range(len(par)-1,0,-1):
            u,v,j = a[i],b[i],par[i]
            k += (u<0)!=(v<0)
            a[j],b[j] = a[j]*u-D*D*b[j]*v,b[j]*u
        return k+((a[0]<0)!=(b[0]<0))
    def cert(par):
        m=len(par)
        A=np.zeros((m,m))
        j=np.arange(1,m)
        A[par[1:],j]=A[j,par[1:]]=1
        w=np.linalg.eigvalsh(A)[-2:][::-1]
        ab=[]
        for j,t in enumerate(w,1):
            p=2*int((t*D-1)//2)+1
            while above(par,p)<j: p-=2
            while above(par,p+2)>=j: p+=2
            ab.append(p)
        a,b=ab
        return a-b-2,a-b+2,a,b,tuple(above(par,p) for p in (a,a+2,b,b+2))
    def attachments(par):
        adj=[[] for _ in par]
        for i,v in enumerate(par[1:],1):
            adj[i].append(v); adj[v].append(i)
        def far(x):
            q=[x]; prev={x:None}
            for u in q:
                for v in adj[u]:
                    if v not in prev:
                        prev[v]=u; q.append(v)
            return q[-1],prev
        v,prev=far(far(0)[0]); path=[]
        while v is not None:
            path.append(v); v=prev[v]
        ids={v:i for i,v in enumerate(path)}
        q=path.copy(); extra=[]
        for u in q:
            for v in adj[u]:
                if v not in ids:
                    ids[v]=len(ids); extra.append((ids[u],ids[v])); q.append(v)
        return len(path)-1,extra
    rows={27:[],28:[]}
    for line in out.splitlines():
        t,*args=line.split()
        if t=="T":
            print("n,total,exact coarse exclusions,retained,ambiguous pivot calls,width,Q:",
                  *args,flush=True)
            continue
        n,x,y,f=map(int,args)
        par=[] if n==27 else [-1]
        readforest(x,-1 if n==27 else 0,par)
        readforest(y,0,par); readforest(f,0,par)
        assert len(par)==n
        at=attachments(par)
        assert at[0]==n-10
        rows[n].append((cert(par),at))
    for n,rs in rows.items():
        rs.sort()
        best=rs[0][0]
        w={27:16,28:8}[n]
        assert best[1]*(1<<18)<w*D
        print("ORDER",n,"first retained (D*g bounds,a,b,counts; attachments)",rs[:3])
        print("All retained with lower gap bound <= incumbent upper:",
              [r for r in rs if r[0][0]<=best[1]])
        cl,cu={27:(1509949470,1509949474),28:(691752902,691752906)}[n]
        print("Strict full-slice ratio interval:",(best[0],cu),(best[1],cl),flush=True)
run()
```

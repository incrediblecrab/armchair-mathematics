```python
from itertools import product, combinations, permutations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

T=((1,0,0),(0,1,0),(1,1,-1))
def norm(v):
    a,b,c=v
    d=gcd(gcd(a,b),c)
    assert d
    if (a or b or c)<0: d=-d
    return a//d,b//d,c//d
def cross(u,v):
    a,b,c=u; x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def reps():
    box={norm(v) for v in product(range(-2,3),repeat=3) if v[:2]!=(0,0)}
    seen=set()
    for e in combinations(sorted(box-set(T)),3):
        if e in seen: continue
        rs=T+e
        images=set()
        for u,v,w in combinations(rs,3):
            p,q,s=cross(u,v),cross(v,w),cross(w,u)
            if not (p[2] and q[2] and s[2] and dot(p,w)): continue
            other=[r for r in rs if r not in (u,v,w)]
            for o,x,y in permutations((p,q,s)):
                dx,dy,do=x[2],y[2],o[2]
                mapped=[]
                for r in other:
                    f=dot(r,o)
                    m=norm(((dot(r,x)*do-f*dx)*dy,(dot(r,y)*do-f*dy)*dx,f*dx*dy))
                    if m not in box: break
                    mapped.append(m)
                else: images.add(tuple(sorted(mapped)))
        assert e in images and images.isdisjoint(seen)
        seen.update(images)
        yield rs,len(images)

# Control at t=4: L=4x+y; M=4x+9y-8; N=2x+y-2.
# M and N meet at (5/7,4/7). Replacing y=4/7 by y=3 gives
# 2t^2-3t-3=0, with both roots real and irrational.
assert norm(cross((4,9,-8),(2,1,-2)))==(5,4,7)
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
using V=array<I,3>;
using B=uint64_t;
const V O{0,0,0}, H{0,0,1}, U{1,0,0}, V0{0,1,0}, INF{0,0,1};
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V rat(I n,I d){
    if(!d)return INF;
    I g=gcd(n,d);if(d<0)g=-g;
    return {0,d/g,-n/g};
}
template<class F> void roots(I a,I b,I c,F f){
    assert(a||b||c);
    if(!a){f(INF); if(b) f(rat(-c,b)); return;}
    assert(max({abs(a),abs(b),abs(c)})<100000000);
    I disc=b*b-4*a*c;
    if(disc<0)return;
    I z=(I)sqrt((long double)disc);
    while((z+1)*(z+1)<=disc)++z;
    while(z*z>disc)--z;
    if(z*z==disc){f(rat(-b+z,2*a)); if(z)f(rat(-b-z,2*a));}
    else {I g=gcd(a,gcd(b,c));if(a<0)g=-g;f(V{a/g,b/g,c/g});}
}
struct Line {V u,v;int site,lab;};
struct Edge {int i,j,k;};
struct Event {B bad=0;vector<Edge> add;};
struct Graph {
    B adj[60]{}, col[7][60]{};
    void put(Edge e){
        B i=B(1)<<e.i,j=B(1)<<e.j;
        adj[e.i]|=j;adj[e.j]|=i;
        col[e.k][e.i]|=j;col[e.k][e.j]|=i;
    }
};
int pc(B a){return __builtin_popcountll(a);}
int ix(B a){return __builtin_ctzll(a);}
map<array<int,3>,I> hist;
I ngr=0,nspec=0,nirr=0,nhit=0,controls=0;
struct Search {
    vector<V> r,p;
    vector<Line> lines;
    map<V,Event> ev;
    array<B,16> group{};
    B all=0;
    Graph gen{};
    int idx,check;
    I genericParallel=0;
    Search(vector<V> reds, vector<V> points,int id,int test=0):r(reds),p(points),idx(id),check(test){
        assert(p.front()==H && r.size()==7 && r.front()==H);
    }
    void add(Line m){
        int i=lines.size();assert(i<60);
        B bit=B(1)<<i;
        auto exclude=[&](I a,I b){
            assert(a||b); ev[rat(-b,a)].bad|=bit;
        };
        for(int k=1;k<7;k++)
            exclude(cross(m.u,r[k])[2],cross(m.v,r[k])[2]);
        for(int j=0;j<(int)p.size();j++)if(j!=m.site)
            exclude(dot(m.u,p[j]),dot(m.v,p[j]));
        assert(dot(m.u,p[m.site])==0 && dot(m.v,p[m.site])==0);
        lines.push_back(m);group[m.site]|=bit;all|=bit;
    }
    void visit(const Graph &g,B av,unsigned need,B chosen,int unsafe,bool changed,V key,bool spec){
        if(!need){
            if(spec&&!changed)return;
            if(check){
                if(key==(check==1?rat(4,1):V{2,-3,-3})){
                    bool q=false,s=false;
                    for(B v=chosen;v;v&=v-1){
                        auto l=lines[ix(v)];
                        q|=l.site==1&&l.lab==4;s|=l.site==2&&l.lab==5;
                    }
                    if(q&&s){assert(pc(unsafe)==3);controls++;}
                }
                return;
            }
            if(!spec&&!unsafe)genericParallel++;
            I weight=spec&&key[0]?2:1;
            hist[{spec?1:0,(int)p.size(),pc(unsafe)}]+=weight;
            if(pc(unsafe)==6){
                nhit+=weight;
                if(nhit<=12){
                    cout<<"HIT class "<<idx<<" special "<<spec<<" parameter ";
                    for(I x:key)cout<<x<<' ';
                    cout<<" sites";for(V q:p)cout<<" ("<<q[0]<<","<<q[1]<<","<<q[2]<<")";
                    cout<<" reds";for(V x:r)cout<<" ("<<x[0]<<","<<x[1]<<","<<x[2]<<")";
                    cout<<" labels(site,carrier)";
                    for(B v=chosen;v;v&=v-1){
                        auto l=lines[ix(v)];cout<<" ("<<l.site<<","<<l.lab<<")";
                    }
                    cout<<endl;
                }
            }
            return;
        }
        int best=100,jbest=-1;B opts=0;
        for(unsigned v=need;v;v&=v-1){
            int j=__builtin_ctz(v);
            B t=av&group[j];int n=pc(t);
            if(!n)return;
            if(n<best){best=n;jbest=j;opts=t;}
        }
        unsigned next=need^(1u<<jbest);
        while(opts){
            int i=ix(opts);opts&=opts-1;
            int w=unsafe;
            for(int k=1;k<7;k++)if(g.col[k][i]&chosen)w|=1<<(k-1);
            visit(g,av&g.adj[i],next,chosen|(B(1)<<i),w,changed||bool(chosen&~gen.adj[i]),key,spec);
        }
    }
    void run(){
        add({U,V0,0,-1});
        for(int j=1;j<(int)p.size();j++)for(int k=0;k<7;k++){
            I z=dot(r[k],p[j]);
            if(!r[k][2]||!z)continue;
            auto at=[&](V l){
                V m;
                for(int d=0;d<3;d++)m[d]=z*l[d]-dot(l,p[j])*r[k][d];
                return m;
            };
            add({at(U),at(V0),j,k});
        }
        for(int i=0;i<(int)lines.size();i++)for(int j=0;j<i;j++){
            auto a=lines[i],b=lines[j];
            if(a.site==b.site)continue;
            V uu=cross(a.u,b.u), vv=cross(a.v,b.v);
            V uv=cross(a.u,b.v),vu=cross(a.v,b.u);
            for(int d=0;d<3;d++)uv[d]+=vu[d];
            for(int k=0;k<7;k++){
                I A=dot(uu,r[k]),B1=dot(uv,r[k]),C=dot(vv,r[k]);
                Edge e{i,j,k};
                if(!(A||B1||C)){gen.put(e);continue;}
                roots(A,B1,C,[&](V t){
                    auto &s=ev[t];
                    if(!(s.bad&(1ull|(1ull<<i)|(1ull<<j))))s.add.push_back(e);
                });
            }
        }
        unsigned need=(1u<<p.size())-2;
        visit(gen,all&gen.adj[0],need,1,0,false,O,false);
        if(!check){assert(genericParallel==1);ngr++;}
        for(auto &[key,s]:ev){
            if((s.bad&1)||s.add.empty())continue;
            Graph g=gen;
            for(auto e:s.add)g.put(e);
            if(!check){nspec++;nirr+=key[0]!=0;}
            visit(g,(all&~s.bad)&g.adj[0],need,1,0,false,key,true);
        }
    }
};
int main(){
    for(int test=1;test<=2;test++){
        vector<V> r={H,U,V0,{1,0,-2},{0,1,-1},{1,0,1},test==1?V{0,7,-4}:V{0,1,-3}};
        Search(r,{H,{2,0,1},{0,2,1}},-1,test).run();
        cout<<"control "<<test<<" cumulative expected-key hits "<<controls<<endl;
        assert(controls==test);
    }
    int id,n;
    while(cin>>id>>n){
        vector<V> r(7),p(n);r[0]=H;
        for(int k=1;k<=6;k++)for(I &x:r[k])cin>>x;
        for(auto &q:p)for(I &x:q)cin>>x;
        Search(r,p,id).run();
    }
    cout<<"generic pencils "<<ngr<<" exceptional keys with a viable new pair "<<nspec
        <<" of which real-quadratic conjugate pairs "<<nirr<<endl;
    for(auto [k,count]:hist)
        cout<<(k[0]?"isolated real parameter":"generic assignment")<<" b="<<k[1]
            <<" unsafe reds="<<k[2]<<" count="<<count<<'\n';
    cout<<"all-unsafe hits "<<nhit<<endl;
}
'''
start=time.monotonic()
rows=[]
nrep=ninput=0
for i,(rs,mult) in enumerate(reps()):
    nrep+=1;ninput+=mult
    ps={norm(p) for r,s in combinations(rs,2) if (p:=cross(r,s))[2]}
    if len(ps)<6: continue
    ps=[(0,0,1)]+sorted(ps-{(0,0,1)})
    rows.append(" ".join(map(str,[i,len(ps),*(x for v in (*rs,*ps) for x in v)])))
assert (nrep,ninput,len(rows))==(3530,14190,3523)
print("six-red representatives",nrep,"input sets",ninput,"single-site pencils",len(rows),flush=True)
with TemporaryDirectory(prefix="redpencil-") as tmp:
    f=Path(tmp)/"s.cpp";exe=Path(tmp)/"s"
    f.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-o",str(exe),str(f)],check=True)
    subprocess.run([str(exe)],input="\n".join(rows)+"\n",text=True,check=True)
print("seconds",round(time.monotonic()-start,1))
```

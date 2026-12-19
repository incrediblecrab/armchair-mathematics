```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import networkx as nx

# The cut computation forces a C5 of deficit <=3. Replay its reconstruction
# WITHOUT a twin-class cutoff. Identify every surviving weighted quotient
# explicitly, including the 1,948 minimum-edge tables previously histogrammed
# but not compared here against the quotients used in the order searches.
def profiles():
    out = set()
    for d in range(4):
        for m in range((d+1)//2, d+1):
            for singles in it.combinations_with_replacement(range(5), 2*m-d):
                lab = (-1,)*(d-m) + singles
                for a in range(d+1):
                    for b in range(d-a+1):
                        deficit = (0, 0, a, b, d-a-b)
                        y = [12-deficit[i]-lab.count(i) for i in range(5)]
                        twice = [y[i]+y[(i-1)%5]+y[(i+1)%5]-y[(i-2)%5]-y[(i+2)%5]
                                 for i in range(5)]
                        if any(v < 2 or v % 2 for v in twice):
                            continue
                        w = tuple(v//2 for v in twice)
                        assert sum(w)+m == 30
                        for f in range(1 << (m*(m-1)//2)):
                            def edge(i, j):
                                a, b = sorted((i, j))
                                return int(a != b and (f >> (b*(b-1)//2+a)) & 1)
                            if any(edge(i,j) and lab[i] == lab[j] >= 0
                                   for i,j in it.combinations(range(m), 2)):
                                continue
                            if any(edge(i,j)*edge(j,k)*edge(i,k)
                                   for i,j,k in it.combinations(range(m), 3)):
                                continue
                            images = []
                            for step in (1, -1):
                                for shift in range(5):
                                    p = tuple((shift+step*i)%5 for i in range(5))
                                    if deficit[p.index(0)] or deficit[p.index(1)]:
                                        continue
                                    ww = tuple(w[p.index(i)] for i in range(5))
                                    for q in it.permutations(range(m)):
                                        ll = tuple(-1 if lab[j]<0 else p[lab[j]] for j in q)
                                        ff = sum(edge(q[j],q[i]) << (i*(i-1)//2+j)
                                                 for i in range(m) for j in range(i))
                                        images.append((ww, ll, ff))
                            ww,ll,ff = min(images)
                            out.add((d,m,*ww,*ll,ff))
    return sorted(out)

src = r"""
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
bool near(int i,int j){return (i+1)%5==j||(j+1)%5==i;}
int d,m,w[5],lab[3],h[3],anc[5],sel[5],base,eF,deg[3],ord[5],remain[6][3];
struct T{array<int,8> f{},hit{};array<int,3> inc{};int mass=0;};
vector<T> pool[5];
long long done=0,leaves=0,good=0;
void tables(int i){
    pool[i].clear();
    int forbidden=0;
    for(int z=0;z<m;++z)if(lab[z]>=0&&near(lab[z],i))forbidden|=1<<z;
    vector<int> opts;
    for(int x=0;x<(1<<m);++x){
        if(x&forbidden)continue;
        int n=0;for(int z=x;z;z&=z-1)n|=h[ct(z)];
        // If a non-neighbour exception sees cycle vertex i, no regular
        // vertex can witness saturation of that missing edge from class i.
        if(!(n&x) && !(anc[i]&~(n|x)))opts.push_back(x);
    }
    T t;t.f[anc[i]]=1;
    auto rec=[&](auto &self,int j,int k)->void{
        if(!k){
            T a=t;
            for(int x=0;x<(1<<m);++x)if(a.f[x]){
                a.mass+=a.f[x]*pc(x);
                for(int z=x;z;z&=z-1)a.inc[ct(z)]+=a.f[x];
                for(int y=1;y<(1<<m);++y)if(x&y)a.hit[y]+=a.f[x];
            }
            pool[i].push_back(a);return;
        }
        for(int z=j;z<(int)opts.size();++z){
            ++t.f[opts[z]];self(self,z,k-1);--t.f[opts[z]];
        }
    };
    rec(rec,0,w[i]-1);
}
bool augment(int j,U a,U &seen,int *mate,const U *g){
    U v=g[j]&a&~seen;
    while(v){
        int i=ct(v);seen|=1u<<i;
        if(mate[i]<0||augment(mate[i],a,seen,mate,g)){mate[i]=j;return true;}
        v&=~seen;
    }
    return false;
}
bool alphaOK(U a,U b,U u,const U *g){
    for(U s=u;;s=(s-1)&u){
        U n=0;
        for(U v=s;v;v&=v-1)n|=g[ct(v)];
        if(!(n&s)){
            U aa=a&~n,bb=b&~n;
            int k=pc(aa)+pc(bb)+pc(s)-12;
            if(k>min(pc(aa),pc(bb)))return false;
            if(k>0){
                int mate[30];fill(mate,mate+30,-1);
                for(;bb&&k;bb&=bb-1){U seen=0;k-=augment(ct(bb),aa,seen,mate,g);}
                if(k)return false;
            }
        }
        if(!s)break;
    }
    return true;
}
void finish(int E){
    ++leaves;U g[30]={};int cls[30],msk[30],cv[5],p=0;
    for(int i=0;i<5;++i){
        cv[i]=p;cls[p]=i;msk[p++]=anc[i];
        for(int x=0;x<(1<<m);++x)
            for(int n=pool[i][sel[i]].f[x]-(x==anc[i]);n>0;--n){cls[p]=i;msk[p++]=x;}
    }
    if(p+m!=30)abort();
    auto add=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<p;++i){
        for(int j=0;j<i;++j)if(near(cls[i],cls[j])&&!(msk[i]&msk[j]))add(i,j);
        for(int z=msk[i];z;z&=z-1)add(i,p+ct(z));
    }
    for(int i=0;i<m;++i)for(int j=0;j<i;++j)if(h[i]>>j&1)add(p+i,p+j);
    U A=g[cv[0]],B=g[cv[1]],R=((1u<<30)-1)&~(A|B);
    if(pc(A)!=12||pc(B)!=12||(A&B)||pc(R)!=6)abort();
    int D=0,nedges=0;
    for(int i:cv)D+=12-pc(g[i]);
    if(D!=d)abort();
    for(int i=0;i<30;++i){
        nedges+=pc(g[i]);if(pc(g[i])>12)return;
        for(int j=0;j<i;++j)
            if(g[i]>>j&1){if(g[i]&g[j])abort();}
            else if(!(g[i]&g[j]))return;
    }
    if(nedges!=2*E)abort();
    if(!alphaOK(A,B,R,g))return;
    ++good;
    vector<int> r,weights;
    for(int i=0;i<30;++i){
        int j=0;while(j<(int)r.size()&&g[i]!=g[r[j]])++j;
        if(j==(int)r.size()){r.push_back(i);weights.push_back(0);}++weights[j];
    }
    cout<<"G "<<E<<" "<<d<<" "<<r.size();
    for(int k:weights)cout<<" "<<k;
    cout<<" ";
    for(int i=0;i<(int)r.size();++i)for(int j=0;j<i;++j)cout<<((g[r[i]]>>r[j])&1);
    cout<<"\n";
}
void search(int k,int score){
    if(k==5){if(score>=171)finish(score);return;}
    int i=ord[k];
    for(int j=0;j<(int)pool[i].size();++j){
        auto &a=pool[i][j];int possible=0;bool ok=true;
        for(int z=0;z<m;++z){
            int left=12-deg[z]-a.inc[z];if(left<0){ok=false;break;}
            possible+=min(left,remain[k+1][z]);
        }
        if(!ok||score+a.mass+possible<171)continue;
        int val=score+a.mass;
        for(int l=0;l<k;++l)if(near(i,ord[l])){
            auto &b=pool[ord[l]][sel[ord[l]]];
            for(int x=1;x<(1<<m);++x)val-=a.f[x]*b.hit[x];
        }
        if(val+possible<171)continue;
        sel[i]=j;
        for(int z=0;z<m;++z)deg[z]+=a.inc[z];
        search(k+1,val);
        for(int z=0;z<m;++z)deg[z]-=a.inc[z];
    }
}
int main(){
    while(cin>>d>>m){
        for(int &x:w)cin>>x;
        fill(anc,anc+5,0);
        for(int i=0;i<m;++i){cin>>lab[i];if(lab[i]>=0)anc[lab[i]]|=1<<i;}
        int f;cin>>f;fill(h,h+3,0);eF=pc(f);
        for(int i=0;i<m;++i)for(int j=0;j<i;++j)if(f>>(i*(i-1)/2+j)&1){
            h[i]|=1<<j;h[j]|=1<<i;
        }
        base=eF;for(int i=0;i<5;++i){base+=w[i]*w[(i+1)%5];tables(i);ord[i]=i;}
        sort(ord,ord+5,[](int i,int j){return pool[i].size()<pool[j].size();});
        for(int z=0;z<m;++z){
            deg[z]=pc(h[z]);remain[5][z]=0;
            for(int j=4;j>=0;--j){
                int a=0;for(auto &t:pool[ord[j]])a=max(a,t.inc[z]);
                remain[j][z]=remain[j+1][z]+a;
            }
        }
        search(0,base);++done;
    }
    cout<<"DONE "<<done<<" "<<leaves<<" "<<good<<"\n";
}
"""

jobs = profiles()
print("Cycle profiles:", sorted(Counter(j[:2] for j in jobs).items()), flush=True)
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(p/"s.cpp"), "-o", str(p/"s")], check=True)
    raw = subprocess.check_output([str(p/"s")], text=True,
                                  input="".join(" ".join(map(str,j))+"\n" for j in jobs))

def template(t):
    r = (t+1)//3
    g = nx.Graph()
    g.add_nodes_from(range(t))
    g.add_edges_from((i,j) for i in range(t) for j in range(i) if r<=i-j<2*r)
    return g

def canonical(w):
    return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w)))

def order_search_inputs(t):
    r=(t+1)//3
    out=set()
    def visit(w, left):
        if len(w)==t:
            if left or canonical(w)!=w:return
            ww=w+w
            if max(sum(ww[i:i+r]) for i in range(t))>12:return
            e=sum(w[i]*sum(ww[i+r:i+2*r]) for i in range(t))//2
            # Which inputs were ACTUALLY exhausted in turns 4 and 7?
            if (t==5 and w==(6,)*5) or (t==8 and e>=171) or (t==11 and e==171):
                out.add((e,t,w))
            return
        lo=w[0]
        hi=min(left-(t-1-len(w))*lo,12-sum(w[-(r-1):]))
        if len(w)==t-1:lo=max(lo,left)
        for x in range(lo,hi+1):visit(w+(x,),left-x)
    for x in range(1,30//t+1):visit((x,),30-x)
    return out

mapping={}
represented=set()
unmatched=Counter()
minimum={}
raw_hist=Counter()
for line in raw.splitlines():
    fields=line.split()
    if fields[0]=="DONE":
        print(line,flush=True)
        assert int(fields[1])==len(jobs)
        continue
    E,d,t=map(int,fields[1:4])
    w=tuple(map(int,fields[4:-1]));bits=fields[-1]
    assert len(w)==t and sum(w)==30
    raw_hist[E,t]+=1
    key=t,bits
    if key not in mapping:
        g=nx.Graph()
        g.add_nodes_from(range(t))
        g.add_edges_from((i,j) for i in range(t) for j in range(i)
                         if bits[i*(i-1)//2+j]=="1")
        mp=None if t not in (5,8,11) else next(
            nx.isomorphism.GraphMatcher(g,template(t)).isomorphisms_iter(),None)
        mapping[key]=None if mp is None else tuple(sorted(range(t),key=mp.get))
    if mapping[key] is None:
        unmatched[E,w,bits]+=1
        continue
    ww=canonical(tuple(w[i] for i in mapping[key]))
    obj=E,t,ww
    represented.add(obj)
    minimum[obj]=min(minimum.get(obj,4),d)

searched=set().union(*(order_search_inputs(t) for t in (5,8,11)))
print("All saturated alpha-valid tables by (edges, classes):",sorted(raw_hist.items()))
print("Identified weight orbits:",sorted(Counter(x[:2] for x in represented).items()))
print("Minimum cycle deficit of identified orbits:",sorted(Counter(minimum.values()).items()))
print("Unidentified labelled quotients:",len(unmatched),"first five:",list(unmatched)[:5])
print("Represented but NOT previously order-searched:",sorted(represented-searched))
print("Order-searched but NOT represented:",sorted(searched-represented))
```

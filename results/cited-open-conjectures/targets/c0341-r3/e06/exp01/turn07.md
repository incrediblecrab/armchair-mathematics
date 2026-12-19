```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
aut = [[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
       for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
assert len(aut)==120
cyc = []
def walk(s,path):
    for w in G[path[-1]]:
        if w==s and 3<=len(path)<=7 and path[1]<path[-1]:
            cyc.append(tuple(ix[tuple(sorted((u,v)))]
                             for u,v in zip(path,path[1:]+(s,))))
        elif w>s and w not in path and len(path)<7:
            walk(s,path+(w,))
for v in G:
    walk(v,(v,))
pats = {}
for h in range(3,8):
    def pats_of(t,left,ds):
        if not t:
            if sum(ds)%2:
                yield tuple((9-z)//2 if z%2 else z//2 for z in ds)
            return
        for z in range(1,left-t+2):
            yield from pats_of(t-1,left-z,ds+(z,))
    pats[h] = sorted(set(pats_of(h,7,())))

# Census all unit-edge skeletons avoiding core C3,C5,C7. For the dense
# strata also enumerate all eligible nonunit labels and test their joint
# terminal intervals exactly; reuse each found coloring on its whole box.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
using namespace std;
using U=uint32_t;using V=uint64_t;
const int n=12,m=30;
int eu[m],ev[m],P[m],ord[m],mask[35],split[35],bad[35];
U image[120][3][1024],s,cyc[1200];
V comp[5][35],full=(V(1)<<35)-1;
vector<U> closing[m],reps[31];unordered_set<U> seen[31];
long long labeled[31],tested[31],eligible[31],palette[31],badcount[31],classdone[31];
struct Clause{int h,e[7],p[7];};
vector<Clause> clauses,checks[m];
int col[n],distm[35][35],solution[n];
struct Box{U has[4];};
vector<Box> boxes;
chrono::steady_clock::time_point start;
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void enumerateF(int j,U x,int count){
    if(count+30-j<12)return;
    if(j==30){
        ++labeled[count];
        if(!seen[count].count(x)){
            reps[count].push_back(x);
            for(int i=0;i<120;i++)seen[count].insert(image[i][0][x&1023]|
                image[i][1][(x>>10)&1023]|image[i][2][x>>20]);
        }
        return;
    }
    enumerateF(j+1,x,count);
    for(U c:closing[j])if((x&c)==c)return;
    enumerateF(j+1,x|(U(1)<<j),count+1);
}
bool color(int used,int sp,array<V,n> dom){
    if(used==4095){copy(col,col+n,solution);return true;}
    int v=-1,sz=99;
    for(int i=0;i<n;i++)if(!(used>>i&1)){
        int b=__builtin_popcountll(dom[i]);if(b<sz){v=i;sz=b;}
    }
    V a=dom[v];
    while(a){
        int z=__builtin_ctzll(a);a&=a-1;
        if(bad[z]&~sp)continue;
        auto d=dom;bool ok=true;col[v]=z;
        for(int e=0;e<m;e++)if(eu[e]==v||ev[e]==v){
            int w=eu[e]^ev[e]^v;
            if(used>>w&1)continue;
            d[w]&=comp[P[e]][z];
            if(!d[w]){ok=false;break;}
        }
        if(ok && color(used|(1<<v),sp|split[z],d))return true;
    }
    return false;
}
int stratum,nd,domain[m],ranke[m];
void labels(int j,array<U,4> levels){
    if(j==nd){
        ++eligible[stratum];
        for(auto it=boxes.rbegin();it!=boxes.rend();++it){
            bool ok=true;for(int a=0;a<3;a++)if(levels[a]&~it->has[a]){ok=false;break;}
            if(ok)return;
        }
        array<V,n>d;d.fill(full);
        ++tested[stratum];
        if(!color(0,0,d)){
            if(++badcount[stratum]<=5){
                cout<<"INTEGRAL FAILURE lex p ";for(int p:P)cout<<p;cout<<endl;
            }
        }else{
            Box b{};
            for(int e=0;e<m;e++){
                int dist=distm[solution[eu[e]]][solution[ev[e]]];
                if(!(P[e]-1<=dist && dist<=P[e]))abort();
                for(int p=1;p<=4;p++)if(p-1<=dist && dist<=p)b.has[p-1]|=U(1)<<e;
            }
            boxes.push_back(b);++palette[stratum];
        }
        return;
    }
    int e=ord[j];
    for(int p=1;p<=3;p++)if(domain[e]>>p&1){
        P[e]=p;bool ok=true;
        for(const auto& c:checks[e]){
            bool hit=true;
            for(int i=0;i<c.h;i++)if(P[c.e[i]]!=c.p[i]){hit=false;break;}
            if(hit){ok=false;break;}
        }
        if(ok){
            auto a=levels;a[p-1]|=U(1)<<e;labels(j+1,a);
        }
    }
}
void checkF(U x){
    // Find exact unary restrictions from the forbidden short odd cycles.
    // After filtering them, check every remaining clause as soon as its
    // last nonunit edge is assigned.
    nd=0;boxes.clear();
    for(int e=0;e<m;e++){
        bool f=x>>e&1;P[e]=f?4:0;domain[e]=f?16:14;checks[e].clear();
        if(!f)ord[nd++]=e;
    }
    vector<Clause> relevant;
    for(const auto& c:clauses){
        bool possible=true;Clause q{};
        for(int i=0;i<c.h;i++){
            int e=c.e[i],p=c.p[i];
            if(!(domain[e]>>p&1)){possible=false;break;}
            if(!(x>>e&1)){q.e[q.h]=e;q.p[q.h++]=p;}
        }
        if(!possible)continue;
        if(q.h==0)return;
        if(q.h==1){domain[q.e[0]]&=~(1<<q.p[0]);if(!domain[q.e[0]])return;}
        else relevant.push_back(q);
    }
    sort(ord,ord+nd,[](int a,int b){
        return __builtin_popcount(domain[a])<__builtin_popcount(domain[b]);});
    for(int i=0;i<nd;i++)ranke[ord[i]]=i;
    for(auto c:relevant){
        int last=-1;bool ok=true;
        for(int i=0;i<c.h;i++){
            if(!(domain[c.e[i]]>>c.p[i]&1)){ok=false;break;}
            last=max(last,ranke[c.e[i]]);
        }
        if(ok)checks[ord[last]].push_back(c);
    }
    labels(0,{});
}
int main(){
    start=chrono::steady_clock::now();
    for(int e=0;e<m;e++)cin>>eu[e]>>ev[e];
    for(int a=0;a<120;a++){
        int perm[m];for(int&v:perm)cin>>v;
        for(int q=0;q<3;q++)for(int j=1;j<1024;j++)
            image[a][q][j]=image[a][q][j&(j-1)]|(U(1)<<perm[10*q+__builtin_ctz(j)]);
    }
    int nc;cin>>nc;while(nc--){
        U x;cin>>x;int j=31-__builtin_clz(x);closing[j].push_back(x^(U(1)<<j));
    }
    cin>>nc;
    while(nc--){Clause c{};cin>>c.h;for(int i=0;i<c.h;i++)cin>>c.e[i]>>c.p[i];clauses.push_back(c);}
    int nm=0;
    for(int i=0;i<128;i++)if(__builtin_popcount((unsigned)i)==3)mask[nm++]=i;
    for(int i=0;i<35;i++){
        int z=mask[i],h=0;
        for(int a=0;a<7;a++)for(int b=a+1;b<7;b++,h++){
            if(((z>>a)^(z>>b))&1)split[i]|=1<<h;
            if(!(z>>a&1) && (z>>b&1))bad[i]|=1<<h;
        }
        for(int j=0;j<35;j++){
            int d=distm[i][j]=__builtin_popcount((unsigned)(z^mask[j]))/2;
            for(int p=1;p<=4;p++)if(p-1<=d&&d<=p)comp[p][i]|=V(1)<<j;
        }
    }
    enumerateF(0,0,0);
    for(int t=30;t>=12;t--)if(labeled[t]){
        cout<<"units "<<t<<" labeled skeletons "<<labeled[t]<<" orbit reps "<<reps[t].size()<<endl;
        unordered_set<U>().swap(seen[t]);
    }
    cout<<"census seconds "<<sec()<<endl;
    for(stratum=30;stratum>=12;--stratum)if(labeled[stratum]){
        for(U x:reps[stratum]){
            if(sec()>220)break;
            checkF(x);++classdone[stratum];
        }
        cout<<"units="<<stratum<<" skeletons_done="<<classdone[stratum]<<"/"<<reps[stratum].size()
            <<" eligible_profiles_on_reps="<<eligible[stratum]<<" exact_CSPs="<<tested[stratum]
            <<" boxes="<<palette[stratum]<<" integral_failures="<<badcount[stratum]
            <<" seconds="<<sec()<<endl;
        if(sec()>220 || badcount[stratum])break;
    }
}'''
odd = [sum(1<<e for e in c) for c in cyc if len(c)%2]
clauses = [(c,p) for c in cyc for p in pats[len(c)]]
data = "\n".join([" ".join(map(str,e)) for e in E]+[" ".join(map(str,a)) for a in aut]+
                 [str(len(odd)),*map(str,odd),str(len(clauses))]+
                 [str(len(c))+" "+" ".join(f"{e} {v}" for e,v in zip(c,p)) for c,p in clauses])
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"dense.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"dense.cpp"),"-o",str(p/"dense")],check=True)
    subprocess.run([str(p/"dense")],input=data,text=True,check=True)
```

```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, shutil, subprocess, time

# The template and admissibility rule were not specified. Use the superset
# of ALL simple eight-vertex bases with the stated degrees/heavy count,
# shifting ANY four arcs forward one layer. Do not require the base itself
# to be 3-connected: that was necessary only for the length-one test.
work = Path(tempfile.mkdtemp(prefix="fourlane-", dir="."))
print("work:", work, flush=True)
I = range(4)
perms = list(permutations(I))
pairs = [(i,j) for i in I for j in I]
def matrix(edges):
    return sum(1 << (4*i+j) for i,j in edges)
def edges(mask):
    return [(i,j) for i,j in pairs if mask >> (4*i+j) & 1]
def margins(mask):
    es = edges(mask)
    return (tuple(sum(i==u for i,j in es) for u in I),
            tuple(sum(j==v for i,j in es) for v in I))
def transform(mask, a, b, rev):
    return matrix((b[j],a[i]) if rev else (a[i],b[j]) for i,j in edges(mask))
def arcword(Rmiss,Cmiss,H,Q):
    rr,cc = set(edges(Rmiss)),set(edges(Cmiss))
    A = ([(i,j) for i,j in pairs if i!=j and (i,j) not in rr]
         + [(4+i,4+j) for i,j in pairs if i!=j and (i,j) not in cc]
         + [(i,4+j) for i,j in edges(H)] + [(4+i,j) for i,j in edges(Q)])
    return sum(1 << (8*u+v) for u,v in A)

# A cycle in the bipartite heavy graph lifts to one or more cycles, so
# Lemma 2.2 requires the seven projected heavy edges to form a tree.
trees, seenH = [], set()
for es in combinations(pairs,7):
    H = matrix(es)
    if H in seenH:
        continue
    U = {0}
    for _ in range(7):
        for i,j in es:
            if i in U or 4+j in U:
                U.update((i,4+j))
    if len(U)!=8:
        continue
    aut = []
    for a in perms:
        for b in perms:
            for rev in (False,True):
                T = transform(H,a,b,rev)
                seenH.add(T)
                if T==H:
                    aut.append((a,b,rev))
    trees.append((H,aut))

offdiag = [(i,j) for i,j in pairs if i!=j]
bases, hist = [], Counter()
for q in (1,2,3):  # q=0: no C->R path in any lift
    light = defaultdict(list)
    for es in combinations(pairs,q):
        Q = matrix(es)
        light[margins(Q)].append(Q)
    misses = [(matrix(es),*margins(matrix(es))) for es in combinations(offdiag,q)]
    for H,aut in trees:
        dout,din = margins(H)
        seen = set()
        for r,ro,ri in misses:
            if any(x>=y for x,y in zip(ro,dout)): continue
            for c,co,ci in misses:
                if any(x>=y for x,y in zip(ci,din)): continue
                for Q in light[co,ri]:
                    if (r,c,Q) in seen: continue
                    for a,b,rev in aut:
                        rr = transform(r,a,a,rev)
                        cc = transform(c,b,b,rev)
                        seen.add((cc if rev else rr,rr if rev else cc,
                                  transform(Q,b,a,rev)))
                    A = arcword(r,c,H,Q)
                    bases.append(A)
                    hist[q]+=1
print("heavy-tree orbits",len(trees),"base orbits by q",dict(hist),flush=True)
# Reversal of all arcs is accompanied by negating the layer index.
# Keep all labelled four-subsets within each representative, no P quotient.
(work/"bases").write_text("\n".join(map(str,bases))+"\n")
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using M=uint32_t;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
int C[32][6],ofs[6],Bpos[64];
int rankm(M x) {
    int k=0,a=0;
    for(;x;x&=x-1) a+=C[lo(x)][++k];
    return ofs[k]+a;
}
struct Sub {M m; int ix[4];};
struct Tab {vector<Sub> tab[5]; int off[6];};
Tab prepare(int n) {
    Tab t;
    for(int k=0;k<=5;k++) t.off[k]=ofs[k]=k?ofs[k-1]+C[n][k-1]:0;
    for(int k=1;k<=4;k++){
        M m=(1u<<k)-1;
        while(m<(1u<<n)){
            Sub a{}; a.m=m; int j=0;
            for(M b=m;b;b&=b-1) a.ix[j++]=rankm(m^(b&-b));
            t.tab[k].push_back(a);
            M v=m&-m,r=m+v;
            m=r|(((m^r)>>2)/v);
        }
    }
    return t;
}
struct Base {
    U A,H=0; int n=0,us[32],vs[32]; unsigned char out[8]{},in[8]{};
    Base(U a):A(a){
        for(int i=0;i<4;i++) H |= A & (U(240)<<(8*i));
        for(U d:{H,A^H}) for(;d;d&=d-1){
            int p=lo(d),u=p/8,v=p%8;
            Bpos[p]=n;us[n]=u;vs[n++]=v;out[u]|=1<<v;in[v]|=1<<u;
        }
    }
};
vector<U> cuts;
void local(const Base &b,const Tab&t,vector<unsigned char>&ok){
    copy(t.off,t.off+6,ofs);
    ok.assign(ofs[5],0);
    for(int e=0;e<7;e++) ok[rankm(1u<<e)]|=1<<e;
    for(U c:cuts){
        U d=c&b.A,h=d&b.H;
        if(!h || pc(d)>5) continue;
        M a=0;
        for(U f=d;f;f&=f-1) a |= 1u<<Bpos[lo(f)];
        for(;h;h&=h-1){
            int e=Bpos[lo(h)];
            ok[rankm(a^(1u<<e))]|=1<<e;
        }
    }
    for(int k=1;k<=4;k++){
        int i=ofs[k];
        for(auto &a:t.tab[k]){
            unsigned v=ok[i];
            for(int j=0;j<k;j++) v |= ok[a.ix[j]];
            ok[i++]=v;
        }
    }
}
// In a layer, f(U)=|N_internal(U)|+# selected lanes with tail in U.
// Min f(U) over U containing s is the fan capacity from s to exits.
// For a deleted shifted heavy edge the other three lanes must ALL be
// used, so its bypass test separates into two independent layer fans.
bool fanfilter(const Base& b,M p){
    unsigned char o[256]{},in[256]{},tl[256]{},hd[256]{};
    unsigned char next[16]{},prev[16]{},laneH=0;
    for(int i=0;i<8;i++){o[1<<i]=b.out[i];in[1<<i]=b.in[i];}
    int j=0;
    for(M a=p;a;a&=a-1,j++){
        int e=lo(a),u=b.us[e],v=b.vs[e];
        o[1<<u]^=1<<v;in[1<<v]^=1<<u;
        tl[1<<u]|=1<<j;hd[1<<v]|=1<<j;
        next[1<<j]=1<<v;prev[1<<j]=1<<u;
        if(e<7)laneH|=1<<j;
    }
    for(int z=1;z<16;z++)if(z&(z-1)){
        next[z]=next[z&(z-1)]|next[z&-z];prev[z]=prev[z&(z-1)]|prev[z&-z];
    }
    unsigned protectedLanes=0;
    for(int z=1;z<256;z++){
        int a=z&-z,d=z^a;
        if(d){
            o[z]=o[d]|o[a];in[z]=in[d]|in[a];tl[z]=tl[d]|tl[a];hd[z]=hd[d]|hd[a];
        }
        int no=pc(o[z]&~z),ni=pc(in[z]&~z);
        if(no+pc(next[tl[z]])<3 || ni+pc(prev[hd[z]])<3)return false;
        if(no+pc(tl[z])==3)protectedLanes|=tl[z];
        if(ni+pc(hd[z])==3)protectedLanes|=hd[z];
    }
    return (laneH&~protectedLanes)==0;
}
int main(int argc,char**argv){
    for(int i=0;i<32;i++){
        C[i][0]=1;
        for(int k=1;k<=5&&k<=i;k++)C[i][k]=C[i-1][k-1]+C[i-1][k];
    }
    map<int,Tab> tabs;
    for(int n:{28,29,30})tabs.emplace(n,prepare(n));
    for(int s=0;s<256;s++)if(pc(s)==2)for(int u=1;u<256;u++)if(!(u&s)){
        int w=255^(s|u); if(!w)continue;
        U c=0;for(int z=u;z;z&=z-1)c|=U(w)<<(8*lo(z));cuts.push_back(c);
    }
    ifstream f(argv[1]); int lim=stoi(argv[2]),doFan=stoi(argv[3]),i=0;
    U a,total=0,localok=0,fanok=0;
    vector<unsigned char> ok;
    while(i<lim && f>>a){
        Base b(a);auto &t=tabs.at(b.n);local(b,t,ok);
        int j=t.off[4];
        total+=t.tab[4].size();
        for(auto &s:t.tab[4])if(ok[j++]==127){
            localok++;
            if(doFan && fanfilter(b,s.m))fanok++;
        }
        i++;
    }
    cout<<"bases "<<i<<" foursets "<<total<<" pass internal necessary cuts "<<localok;
    if(doFan)cout<<" also pass intact layer neighborhoods and all shifted-heavy tests "<<fanok;
    cout<<endl;
}
'''
(work/"s.cpp").write_text(src)
cxx = shutil.which("g++") or shutil.which("clang++")
if cxx:
    subprocess.run([cxx,"-O3","-march=native","-std=c++17",str(work/"s.cpp"),"-o",str(work/"s")],check=True)
    def run(limit,fan):
        t=time.monotonic()
        subprocess.run([str(work/"s"),str(work/"bases"),str(limit),str(fan)],check=True)
        return time.monotonic()-t
    dt=run(len(bases),0)
    print("full local-cut sieve seconds",round(dt,2),flush=True)
    dt1=run(min(100,len(bases)),1)
    if dt+dt1*len(bases)/min(100,len(bases))<225:
        run(len(bases),1)
else:
    print("No C++ compiler; base enumeration complete, sieve not run.")
```

```python
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

import networkx as nx
from pysat.solvers import Solver

patches = [
    b"OBOGcSC_HG?R_??Gg?@?@", b"OIOGcSC_HG?R_??Gc??_@",
    b"O]?GOKG?[@GBG?C?__?C@", b"OAOg_S?_cA?dK??KoCB??",
    b"OIO__SC_cAOCK??K`_??X",
]
for i, code in enumerate(patches, 1):
    g = nx.from_graph6_bytes(code)
    classes = defaultdict(list)
    for u,v in combinations([a for a,d in g.degree() if d == 2], 2):
        if g.has_edge(u,v):
            classes["adjacent"].append((u,v))
        else:
            h = g.copy()
            h.add_edge(u,v)
            classes["eligible" if nx.check_planarity(h)[0] else "noncofacial"].append((u,v))
    print("Patch", i, dict(classes), flush=True)

# Generate connected lobes with one deficient vertex and, separately,
# connected cubic components. Old neighbors are chosen as subsets; newly
# discovered neighbors receive consecutive labels. This visits a BFS
# labeling of every connected graph with the prescribed degree sequence.
gen = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using P=vector<unsigned>;
int n,lobe;
unsigned a[18],all;
bool tfOnly;
unordered_set<string> seen;
int pc(unsigned x){return __builtin_popcount(x);}
int bit(unsigned x){return __builtin_ctz(x);}
string canon(P p){
    for(;;){
        P q;
        for(unsigned c:p){
            pair<uint64_t,int> z[18];int nz=0;
            for(unsigned s=c;s;s&=s-1){
                int v=bit(s);uint64_t t=0;
                for(unsigned b:p)t=4*t+pc(a[v]&b);
                z[nz++]={t,v};
            }
            sort(z,z+nz);
            for(int i=0;i<nz;){
                unsigned b=0;int j=i;
                while(j<nz&&z[j].first==z[i].first)b|=1u<<z[j++].second;
                q.push_back(b);i=j;
            }
        }
        if(q.size()==p.size())break;
        p.swap(q);
    }
    int k=-1;
    for(int i=0;i<(int)p.size();i++)
        if(pc(p[i])>1&&(k<0||pc(p[i])<pc(p[k])))k=i;
    if(k<0){
        string out;unsigned b=0;int t=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            b=2*b+bool(a[bit(p[i])]&p[j]);
            if(++t==6){out+=char(63+b);b=t=0;}
        }
        if(t)out+=char(63+(b<<(6-t)));return out;
    }
    string best;
    for(unsigned s=p[k];s;s&=s-1){
        unsigned x=s&-s;P q=p;q[k]=x;q.insert(q.begin()+k+1,p[k]^x);
        string c=canon(q);if(best.empty()||c<best)best=move(c);
    }
    return best;
}
void emit(){
    if(!tfOnly){
        int sum=0,mx=0;
        for(int i=0;i<n;i++)for(unsigned s=a[i]>>(i+1);s;s&=s-1){
            int t=pc(a[i]&a[i+1+bit(s)]);sum+=t;mx=max(mx,t);
        }
        if(sum!=3*mx)return;
    }
    // A degree-two root remains first in the canonical ordering.
    string c=canon(lobe?P{1u,all^1u}:P{all});
    if(seen.insert(c).second)cout<<lobe<<" "<<char(63+n)<<c<<"\n";
}
void grow(int i,int next);
void choose(int i,int next,unsigned old,int need){
    if(need<=n-next){
        unsigned b=((1u<<need)-1)<<next;a[i]|=b;
        for(int j=next;j<next+need;j++)a[j]|=1u<<i;
        grow(i+1,next+need);
        for(int j=next;j<next+need;j++)a[j]^=1u<<i;
        a[i]^=b;
    }
    if(!need)return;
    while(old){
        unsigned w=old&-old;old^=w;int j=bit(w);
        if(tfOnly&&(a[i]&a[j]))continue;
        a[i]|=w;a[j]|=1u<<i;
        choose(i,next,old,need-1);
        a[i]^=w;a[j]^=1u<<i;
    }
}
void grow(int i,int next){
    if(i==n){emit();return;}
    if(i==next)return;
    unsigned old=0;
    for(int j=i+1;j<next;j++)if(pc(a[j])<3&&!(a[i]&(1u<<j)))old|=1u<<j;
    choose(i,next,old,3-(lobe&&i==0)-pc(a[i]));
}
int main(){
    for(lobe=0;lobe<=1;lobe++)for(n=lobe?3:4;n<=(lobe?17:14);n+=2){
        tfOnly=lobe&&n>13;all=(1u<<n)-1;seen.clear();grow(0,1);
    }
}
'''

def verify(n,E,T):
    assert len(T)==8 and all(0<=m<1<<n for m in T)
    assert all(sum(m>>a&1 for m in T)==3 for a in range(n))
    assert all(not ((m>>a)&(m>>b)&1) for m in T for a,b in E)

def tickets(n,E,u=0,v=None):
    def var(a,k): return 1+8*a+k
    with Solver(name="minicard") as s:
        for a in range(n):
            colors=[var(a,k) for k in range(8)]
            s.add_atmost(colors,3)
            s.add_atmost([-c for c in colors],5)
        for a,b in E:
            for k in range(8):
                s.add_clause([-var(a,k),-var(b,k)])
        for shared,vm in ((1,25),(2,11)) if v is not None else ((0,0),):
            fixed={u:7}
            if v is not None: fixed[v]=vm
            units=[var(a,k) if (m>>k&1) else -var(a,k)
                   for a,m in fixed.items() for k in range(8)]
            if not s.solve(assumptions=units): continue
            pos=set(s.get_model())
            T=tuple(sum(1<<a for a in range(n) if var(a,k) in pos) for k in range(8))
            verify(n,E,T)
            if v is not None: assert sum((m>>u)&(m>>v)&1 for m in T)==shared
            return T
    raise RuntimeError(("No eight-ticket certificate; run unrestricted LP",n,E,u,v))

with TemporaryDirectory(prefix="ht-components-",dir=".") as name:
    p=Path(name).resolve()
    (p/"gen.cpp").write_text(gen)
    subprocess.run(["c++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=p,check=True,timeout=30)
    raw=subprocess.check_output(["./gen"],cwd=p,timeout=180).splitlines()

intact=defaultdict(list)
marked=defaultdict(list)
for row in raw:
    kind,code=row.split()
    kind=int(kind)
    g=nx.from_graph6_bytes(code)
    n=len(g)
    assert nx.is_connected(g) and all(d==3-(kind==1 and a==0) for a,d in g.degree())
    if not nx.check_planarity(g)[0]: continue
    E=tuple(g.edges())
    nt=sum(nx.triangles(g).values())//3
    if not nt:
        intact[kind,n].append((E,tickets(n,E)))
    if kind and n>13: continue
    for u,v in E:
        if len(g[u].keys() & g[v].keys())!=nt: continue
        H=tuple(e for e in E if e!=(u,v))
        marked[kind,n].append((H,tickets(n,H,u,v),(u,v)))

for kind in (0,1):
    print("Cubic components" if kind==0 else "Bridge lobes",
          "(order, intact classes, marked edge records):",
          [(n,len(intact[kind,n]),len(marked[kind,n]))
           for n in (range(4,15,2) if kind==0 else range(3,18,2))],flush=True)

def combine(n,L,m,R,bridge,marked_ports,root_overlap=None):
    E,T=L
    F,S=R
    if root_overlap is not None:
        # Relabel right tickets so exactly root_overlap tickets contain both roots.
        left=[k for k in range(8) if T[k]&1]
        other=[k for k in range(8) if not T[k]&1]
        target=set(left[:root_overlap]+other[:3-root_overlap])
        on=iter(s for s in S if s&1)
        off=iter(s for s in S if not s&1)
        S=tuple(next(on) if k in target else next(off) for k in range(8))
    U=[a|(b<<n) for a,b in zip(T,S)]
    H=E+tuple((a+n,b+n) for a,b in F)+(((0,n),) if bridge else ())
    verify(n+m,H,U)
    u,v=marked_ports
    x=sum((z>>u)&(z>>v)&1 for z in U)
    assert x in (1,2)
    return x

hist=Counter()
for n in range(3,18,2):
    for m in range(3,23-n,2):
        for i,L in enumerate(intact[1,n]):
            for R in (intact[1,m][i:] if n==m else intact[1,m]) if n<=m else ():
                x=combine(n,L,m,R,False,(0,n),1)
                hist["deleted bridge",n+m,x]+=1
        for E,T,uv in marked[1,n]:
            for R in intact[1,m]:
                x=combine(n,(E,T),m,R,True,uv,0)
                hist["other deletion with a bridge",n+m,x]+=1

for n in range(4,15,2):
    for m in range(4,min(14,22-n)+1,2):
        for E,T,uv in marked[0,n]:
            for R in intact[0,m]:
                x=combine(n,(E,T),m,R,False,uv)
                hist["disconnected",n+m,x]+=1

for mode in ("deleted bridge","other deletion with a bridge","disconnected"):
    print(mode,"(order, x=1/8 records, x=1/4 records):",
          [(n,hist[mode,n,1],hist[mode,n,2]) for n in range(4,23,2)
           if hist[mode,n,1]+hist[mode,n,2]],flush=True)
```

```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, subprocess, shutil
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=monotonic()
E12=tuple(combinations(range(12),2))
B12={e:i+1 for i,e in enumerate(E12)}
pool=IDPool(start_from=67)
cs=[[B12[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
for a,b,c,d,e,f in combinations(range(12),6):
    cs.append([-B12[a,f],-B12[b,f],-B12[b,e],-B12[c,e],-B12[c,d]])
def card(C,pool,ls,k,g=()):
    if k>=len(ls): return
    if k<0: C.append(list(g)); return
    C.extend([*g,*q] for q in CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
for i in range(12): card(cs,pool,[-v for e,v in B12.items() if i in e],5)
card(cs,pool,list(B12.values()),38)
card(cs,pool,[-v for v in B12.values()],29)
words=[]
with Solver(name='g4',bootstrap_with=cs) as s:
    while s.solve():
        pos=set(s.get_model())
        adj=[0]*12
        for (i,j),v in B12.items():
            if v in pos:
                adj[i]|=1<<j
                adj[j]|=1<<i
        words.append(adj)
        s.add_clause([-v if v in pos else v for v in B12.values()])
hist=Counter(sum(x.bit_count() for x in a)//2 for a in words)
assert hist=={37:30,38:271},hist
print("independent SAT enumeration of ordered U:",sorted(hist.items()),flush=True)

# A red pair of covered columns must miss a blue clique of U. Test the
# PAIR IN ONE ORDER, not just its columns in separately chosen orders.
# Similarly, a red triple must hit all U. Test the seven possible
# nonempty induced red graphs on two/three labelled covered vertices
# as needed below: red edges, two-edge wedges, and triangles. A required
# nonedge may be either colour for the two-column restrictions, but for
# each wedge and triangle we use its actual colour. The contracted
# minimum is blue to every covered column, red to U.
cpp=r'''
#include <iostream>
#include <vector>
#include <array>
#include <set>
#include <map>
#include <algorithm>
using namespace std;
int bc(int x){return __builtin_popcount((unsigned)x);}
int bit(int x){return __builtin_ctz((unsigned)x);}
struct Row{int gap,m,d;};
int B[12];
bool ap(const Row* rows,int k,int red){
    int ord[16],n=0;
    ord[n++]=15;
    for(int g=0;g<=12;g++){
        for(int j=0;j<k;j++)if(rows[j].gap==g)ord[n++]=12+j;
        if(g<12)ord[n++]=g;
    }
    int adj[16]={};
    for(int i=0;i<12;i++)adj[i]=B[i];
    for(int j=0;j<k;j++){
        int id=j+12;
        adj[id]=rows[j].m|(1<<15);
        adj[15]|=1<<id;
        for(int a=rows[j].m;a;a&=a-1)adj[bit(a)]|=1<<id;
    }
    for(int i=0,h=0;i<k;i++)for(int j=i+1;j<k;j++,h++){
        if(!(red&(1<<h))){adj[12+i]|=1<<(12+j);adj[12+j]|=1<<(12+i);}
    }
    int seen=0,late=0,starts=0,pre[16]={};
    for(int h=0;h<n;h++){
        int v=ord[h],z=adj[v]&seen;
        for(int a=z&starts;a;a&=a-1)if(z&pre[bit(a)])return true;
        int add=0;
        for(int a=z&late;a;a&=a-1)add|=pre[bit(a)];
        starts|=z&add;late|=z;pre[v]=seen;seen|=1<<v;
    }
    return false;
}
int main(){
    int ng;cin>>ng;
    set<array<int,4>> pairs;
    set<array<int,5>> tris;
    map<int,int> pairwords,triw;
    for(int it=0;it<ng;it++){
        int e=0;for(int &b:B){cin>>b;e+=bc(b);}e/=2;
        bool clique[4096];clique[0]=true;
        for(int m=1;m<4096;m++){
            int i=bit(m),r=m&(m-1);clique[m]=clique[r]&&!(r&~B[i]);
        }
        vector<Row>A;
        for(int g=0;g<=12;g++){
            bool ok[4096];ok[0]=true;
            for(int m=0;m<4096;m++){
                Row a{g,m,bc(m)};
                if(a.d>42-e){ok[m]=false;continue;}
                bool viable=true;
                for(int b=m;b;b&=b-1)if(!ok[m^(b&-b)]){viable=false;break;}
                ok[m]=viable&&!ap(&a,1,0);
                if(ok[m])A.push_back(a);
            }
        }
        int n=A.size();vector<vector<int>> next(n);
        bool haspair=false,hastri=false;
        for(int a=0;a<n;a++)for(int b=0;b<n;b++){
            if(A[b].gap<A[a].gap||!clique[4095^(A[a].m|A[b].m)])continue;
            Row w[]={A[a],A[b]};
            if(ap(w,2,1))continue;
            haspair=true;next[a].push_back(b);
            pairs.insert({e,1,A[a].d,A[b].d});
        }
        // Only red triangles here. Wedges need the possibly large
        // Cartesian product of the two outer rows; leave them relaxed.
        for(int a=0;a<n;a++)for(int b:next[a])for(int c:next[b]){
            if((A[a].m|A[b].m|A[c].m)!=4095)continue;
            if(!binary_search(next[a].begin(),next[a].end(),c))continue;
            Row w[]={A[a],A[b],A[c]};
            if(ap(w,3,7))continue;
            hastri=true;tris.insert({e,7,A[a].d,A[b].d,A[c].d});
        }
        pairwords[e]+=haspair;triw[e]+=hastri;
    }
    for(auto x:pairs)cout<<"P "<<x[0]<<" "<<x[2]<<" "<<x[3]<<"\n";
    for(auto x:tris)cout<<"T "<<x[0]<<" "<<x[2]<<" "<<x[3]<<" "<<x[4]<<"\n";
    for(auto [e,n]:pairwords)cout<<"N "<<e<<" "<<n<<" "<<triw[e]<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'a.cpp').write_text(cpp)
    compiler=shutil.which("g++") or shutil.which("clang++")
    assert compiler
    subprocess.run([compiler,'-O3','-std=c++17',str(d/'a.cpp'),'-o',str(d/'a')],check=True)
    data=str(len(words))+'\n'+'\n'.join(' '.join(map(str,w)) for w in words)
    rows=subprocess.run([str(d/'a')],input=data,text=True,capture_output=True,check=True,
                        timeout=max(1,235-(monotonic()-start))).stdout.splitlines()
allowed={(e,k):set() for e in hist for k in (2,3)}
for line in rows:
    tag,*z=line.split()
    e,*v=map(int,z)
    if tag=='N':
        print("U with a jointly legal red pair / triple",e,*v,flush=True)
    else:
        allowed[e,2 if tag=='P' else 3].add(tuple(v))
for key,vals in sorted(allowed.items()):
    print("ordered hits",key,sorted(vals),flush=True)

# Projection back to [1,8]+the five covered suffix columns. At u=12,
# EVERY c blue-covers every red prefix edge. Thus if A is blue-complete
# in C, P+A is red-triangle-free. For |A|=4 its FULL ordered colouring
# must be among the 301, with last four blue-complete.
catalog=[w for w in words if all(w[i]>>j&1 for i,j in combinations(range(8,12),2))]
print("catalogue entries for P + blue K4 of covered columns:",len(catalog),flush=True)
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
P=tuple(range(8))
D=tuple(range(8,13))
V=P+D
def projection(e):
    pool=IDPool()
    E=tuple(combinations(V,2))
    B={f:pool.id() for f in E}
    C=[]
    def edges(q): return [B[f] for f in combinations(q,2)]
    def atmost(ls,k,guard=()): card(C,pool,ls,k,guard)
    def atleast(ls,k,guard=()): atmost([-v for v in ls],len(ls)-k,guard)
    for q in combinations(P,3): C.append(edges(q))
    for a,b in combinations(P,2):
        for c in D: C.append(edges((a,b,c)))
    for q in combinations(D,4): C.append(edges(q))
    for q in combinations(V,5): C.append(edges(q))
    for a,b,c,d,h,j in combinations(V,6):
        C.append([-B[a,j],-B[b,j],-B[b,h],-B[c,h],-B[c,d]])
    for a in P: atleast([b for f,b in B.items() if a in f],6)
    maxx=42-e
    val={c:[pool.id() for _ in range(maxx+1)] for c in D}
    hit={c:[pool.id() for _ in range(maxx)] for c in D}
    for c in D:
        C.append(val[c]);atmost(val[c],1)
        for z,g in enumerate(val[c]):
            for h,b in enumerate(hit[c],1): C.append([-g,b if z>=h else -b])
        C.append([B[a,c] for a in P])
        atleast([b for f,b in B.items() if c in f]+hit[c],6)
    x=sum(hit.values(),[])
    total=list(B.values())+x
    atleast(total,87-e);atmost(total,90-e)
    suffix=edges(D)+x
    atleast(suffix,47-e);atmost(suffix,55-e) # 56,57 excluded for u=12; 58 excluded
    for k in (2,3):
        for q in combinations(D,k):
            for v in product(range(maxx+1),repeat=k):
                if v not in allowed[e,k]:
                    C.append(edges(q)+[-val[c][z] for c,z in zip(q,v)])
    for k in range(1,6):
        for A in combinations(D,k):
            guard=[-b for b in edges(A)]
            if k==5:
                C.append(guard);continue
            if k<4:
                atleast(edges(P+A),L3[8+k],guard)
                continue
            tags=[]
            for w in catalog:
                g=pool.id();tags.append(g)
                for i,j in E12:
                    b=B[(P+A)[i],(P+A)[j]]
                    C.append([-g,b if w[i]>>j&1 else -b])
            C.append(guard+tags)
    return C,B,val,suffix,pool

def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as s:
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            q=list(map(int,w));assert q.pop()==0
            assert not s.propagate(assumptions=[-b for b in q])[0],n
            s.add_clause(q);n+=1
            if not q:return n
        assert not s.propagate()[0]
        return n

for e in (38,37):
    C,B,val,suffix,pool=projection(e)
    for m in range(55,46,-1):
        if monotonic()-start>260: break
        cs=C.copy()
        card(cs,pool,suffix,m-e)
        card(cs,pool,[-v for v in suffix],len(suffix)-(m-e))
        with Solver(name='g4',bootstrap_with=cs,with_proof=True) as s:
            s.conf_budget(30000)
            res=s.solve_limited()
            if res is True:
                pos=set(s.get_model())
                redmask=sum(1<<j for j,(f,b) in enumerate(B.items()) if b not in pos)
                ds=tuple(next(i for i,v in enumerate(val[c]) if v in pos) for c in D)
                print("relaxed projection ONLY",e,m,hex(redmask),ds,flush=True)
            elif res is False:
                print("checked projection UNSAT: e(U),m(S),RUP additions",e,m,
                      rup(cs,s.get_proof() or []),flush=True)
            else:
                print("UNKNOWN",e,m,flush=True)
```

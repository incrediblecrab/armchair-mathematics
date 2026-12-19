```python
from itertools import combinations as C, product
from collections import Counter
from pathlib import Path
from time import monotonic
from threading import Timer
import tempfile, subprocess, shutil, gzip
from hashlib import sha256
import networkx as nx
from pysat.solvers import Glucose4, Minisat22

# Case a=19: classify the tightest prefix branch, e(P)=58 and
# minimum blue degree 5 on P=[18]. A degree-5 root v has 12 red
# neighbours U, red-triangle-free, with 37 or 38 blue edges.
# W denotes the five blue neighbours of v. First enumerate ALL
# cross-degree vectors, before using any particular colouring of U.
clock=monotonic()
shapes=[]
for gid,W in enumerate(nx.graph_atlas_g()):
    if len(W)!=5: continue
    h=W.number_of_edges()
    D=nx.complement(W)
    if h==10 or max(map(len,nx.find_cliques(D)))>=4: continue
    redpairs=list(D.edges())
    redtrip=[s for s in C(range(5),3) if all(D.has_edge(i,j) for i,j in C(s,2))]
    for eu in (37,38):
        c=58-5-eu-h
        if c<0: continue
        limits=[range(max(0,4-W.degree(i)),43-eu) for i in range(5)]
        for z in product(*limits):
            if sum(z)!=c: continue
            # Common red neighbours in U of a red pair form a blue
            # clique; a red triple can have no common red neighbour.
            if any(z[i]+z[j]<7 for i,j in redpairs): continue
            if any(sum(z[i] for i in s)<12 for s in redtrip): continue
            shapes.append((eu,gid,tuple(redpairs),z))
print("complete tight prefix degree profiles (core edges, atlas ID, red pairs, cross degrees):",
      len(shapes),shapes[:60],flush=True)

# The 37-edge core has just one unordered type (turn 3). Enumerate
# its ordered versions here. Treat any 38-edge branch as untested,
# rather than silently substituting the 37-edge catalogue.
r=int("14c73980e61ae0879",16)
P12=tuple(C(range(12),2))
R=[0]*12
for k,(i,j) in enumerate(P12):
    if r>>k&1:R[i]|=1<<j;R[j]|=1<<i
tw=[sum(1<<j for j in range(i) if not ((R[i]^R[j])&~((1<<i)|(1<<j))))
    for i in range(12)]
cores=set()
def orders(o,rem,pred,S,T):
    if not rem:
        cores.add(tuple(sum(1<<j for j in range(12) if j!=i and not
                            (R[o[i]]>>o[j]&1)) for i in range(12)))
        return
    q=rem
    while q:
        bit=q&-q;q^=bit;v=bit.bit_length()-1
        if tw[v]&rem:continue
        b=pred[v]
        if (b&(b-1))&T:continue
        hit=S&b
        nt=T|(b&((1<<(hit.bit_length()-1))-1)) if hit else T
        pp=pred.copy()
        for u in range(12):
            if rem>>u&1 and u!=v and not(R[v]>>u&1):
                pp[u]|=1<<len(o)
        orders(o+(v,),rem^bit,pp,S|b,nt)
orders((),4095,[0]*12,0,0)
assert len(cores)==30

# Generate tight prefix graphs for the W=K5 minus one edge profiles.
# Their structure is forced: four indistinguishable universal
# vertices of a blue K6 minus edge yz (the four include v); only
# y,z meet U in blue. Their disjoint blue neighbourhoods partition
# the complement of a blue K5 in U. Exhaust the merges of the core
# order with these six vertices; compute T(P) for every survivor.
simple=[x for x in shapes if x[0]==37 and len(x[2])==1 and
        x[3][x[2][0][0]]+x[3][x[2][0][1]]==7 and sum(x[3])==7]
print("degree profiles covered by K6-minus-edge enumeration:",len(simple),
      "other branches:",len(shapes)-len(simple),flush=True)
sizes={z[i] for _,_,((i,j),),z in simple}|{z[j] for _,_,((i,j),),z in simple}
inputs=[]
for A in sorted(cores):
    for q in C(range(12),5):
        if not all(A[i]>>j&1 for i,j in C(q,2)):continue
        rest=4095^sum(1<<i for i in q)
        x=rest
        while x:
            y=rest^x
            if x<y and x.bit_count() in sizes and y.bit_count() in sizes:
                inputs.append((*A,x,y))
            x=(x-1)&rest
print("ordered-core / unordered special-pair templates",len(inputs),flush=True)

src=r'''
#include <array>
#include <algorithm>
#include <iostream>
#include <set>
#include <chrono>
using namespace std;
using P=array<int,18>;
int A[18],ordr[18],hist[19]={},ncase=0;
long long nodes=0,allorders=0;
set<P> store;
auto beginTime=chrono::steady_clock::now();
bool timeoutflag=false;
void dfs(int n,int core,int twins,int rem,int S,int T,P pred){
    if(timeoutflag)return;
    if((++nodes&65535)==0 &&
       chrono::duration<double>(chrono::steady_clock::now()-beginTime).count()>69){
        timeoutflag=true;return;
    }
    // A suffix red edge exists (H has six vertices all blue to 25).
    // At most two AP4 starts in P see that edge, leaving <=12
    // common red neighbours. Thus the full prefix has |T(P)|<=14.
    if(__builtin_popcount((unsigned)T)>14)return;
    if(!rem){
        allorders++;
        P a{};
        for(int i=0;i<18;i++)for(int j=0;j<18;j++)
            if(A[ordr[i]]>>ordr[j]&1)a[i]|=1<<j;
        if(store.insert(a).second)hist[__builtin_popcount((unsigned)T)]++;
        return;
    }
    int choices=((core<12)?1<<core:0)|((twins<4)?1<<(14+twins):0)|(3<<12);
    for(int q=rem;q;q&=q-1){
        int v=__builtin_ctz((unsigned)q),b=pred[v];
        // Already forbidden in the subsequence prefix+v: v cannot
        // appear anywhere later, irrespective of interleaving.
        if((b&(b-1))&T)return;
    }
    for(int q=rem&choices;q;q&=q-1){
        int v=__builtin_ctz((unsigned)q),b=pred[v],t=T,rest=rem^(1<<v);
        int hit=b&S;
        if(hit)t|=b&((1<<(31-__builtin_clz((unsigned)hit)))-1);
        P p=pred;
        for(int w=rest&A[v];w;w&=w-1)p[__builtin_ctz((unsigned)w)]|=1<<n;
        ordr[n]=v;
        dfs(n+1,core+(v<12),twins+(v>=14),rest,S|b,t,p);
    }
}
int main(){
    int N;cin>>N;
    for(int k=0;k<N;k++){
        for(int i=0;i<12;i++)cin>>A[i];
        int x,y;cin>>x>>y;
        for(int i=12;i<18;i++){
            A[i]=((63<<12)^(1<<i));
            if(i==12)A[i]=(A[i]^(1<<13))|x;
            if(i==13)A[i]=(A[i]^(1<<12))|y;
        }
        for(int i=0;i<12;i++){
            if(x>>i&1)A[i]|=1<<12;
            if(y>>i&1)A[i]|=1<<13;
        }
        dfs(0,0,0,(1<<18)-1,0,0,P{});
        if(timeoutflag)break;
        ncase++;
    }
    cout<<"SEARCH "<<ncase<<" "<<N<<" "<<nodes<<" "<<allorders<<" "<<store.size()<<endl;
    cout<<"HIST";for(int i=0;i<=18;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];cout<<endl;
    for(auto &a:store){cout<<"P";for(int x:a)cout<<" "<<x;cout<<endl;}
}
'''
out=Path(tempfile.mkdtemp(prefix="ap6-tight-prefix-"))
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/"t.cc").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(d/"t.cc"),"-o",str(d/"t")],check=True)
    data=str(len(inputs))+"\n"+"\n".join(" ".join(map(str,row)) for row in inputs)+"\n"
    ans=subprocess.run([str(d/"t")],input=data,text=True,capture_output=True,check=True)
orders18=[]
for row in ans.stdout.splitlines():
    if row.startswith("P "):orders18.append(tuple(map(int,row.split()[1:])))
    else:print(row,flush=True)

# With P fixed, only 108 cross and 15 suffix colours remain. Generate
# precisely the possible forbidden copies touching those variables.
# Unit blue clauses at safe suffix edges are optional, not needed.
# Identical residual CNFs need just one proof. A SAT model is always
# checked against all 230230 vertex sets of the original problem.
V=tuple(range(25))
H=tuple(range(18,24))
free=tuple((u,v) for u,v in C(range(24),2) if v>=18)
E={p:k+1 for k,p in enumerate(free)}
allpairs=tuple(C(V,2))
from functools import lru_cache
@lru_cache(None)
def schemata():
    schema=[{},{}]
    def add(t,edges):
        known=[]; vs=[]
        for i,j in edges:
            if j==24:
                if (i>=18)!=bool(t):return
            elif j<18:known.append((i,j))
            else:vs.append(-E[i,j] if t else E[i,j])
        schema[t].setdefault(tuple(known),set()).add(tuple(sorted(vs)))
    for s in C(V,5):add(0,C(s,2))
    for x,b,c,d,e,f in C(V,6):add(1,((x,f),(b,f),(b,e),(c,e),(c,d)))
    return schema

def cnf(P):
    cl=set()
    for col,d in enumerate(schemata()):
        for known,clauses in d.items():
            if all(bool(P[i]>>j&1)==bool(col) for i,j in known):
                cl.update(clauses)
    # Subsumption is only an efficiency improvement; retain long
    # clauses if there are many candidate subsets.
    short={c for c in cl if len(c)<=2}
    return sorted(c for c in cl if c in short or not any(
        p in short for k in (1,2) for p in C(c,k)))

def check(cl,pr):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True;break
        for line in pr:
            a=line.split()
            if not a or a[0]=="d":continue
            assert a[-1]=="0"
            c=list(map(int,a[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:return False
            if not c:return True
            if not dead:dead=not s.add_clause(c,no_return=False)
    return False

hist=Counter()
seen=set()
for k,P in enumerate(orders18):
    if monotonic()-clock>243:break
    cl=cnf(P)
    digest=sha256(repr(cl).encode()).hexdigest()
    if digest in seen:
        hist["duplicate checked CNF"]+=1;continue
    with Glucose4(bootstrap_with=cl,with_proof=True) as g:
        g.conf_budget(18000)
        tm=Timer(1.0,g.interrupt);tm.start()
        try:res=g.solve_limited(expect_interrupt=True)
        finally:tm.cancel();tm.join()
        if res is None:
            hist["unknown"]+=1;continue
        if res is True:
            pos=set(g.get_model())
            blue={p for p,v in E.items() if v in pos}|{(i,24) for i in H}
            blue.update((i,j) for i,j in C(range(18),2) if P[i]>>j&1)
            nk=sum(all(p not in blue for p in C(s,2)) for s in C(V,5))
            na=sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=blue for x,b,c,d,e,f in C(V,6))
            mask=hex(sum(1<<i for i,p in enumerate(allpairs) if p not in blue))
            print("full certificate: a=19, red K5 / 53130",nk,
                  "blue AP6 / 177100",na,"red mask",mask,flush=True)
            assert nk==na==0
            hist["witness"]+=1;break
        pr=g.get_proof()
    assert check(cl,pr)
    seen.add(digest)
    hist["checked UNSAT"]+=1
    with gzip.open(out/(digest+".rup.gz"),"wt",compresslevel=1) as w:
        w.write("\n".join(pr)+"\n")
    with gzip.open(out/(digest+".cnf.gz"),"wt",compresslevel=1) as w:
        w.write(f"p cnf {len(E)} {len(cl)}\n")
        for c in cl:w.write(" ".join(map(str,c))+" 0\n")
    if len(seen)<=3:
        print("checked prefix",k,"adjacency",P,"proof lines",len(pr),
              "CNF key",digest,flush=True)
print("exact suffix extensions of tight ordered prefixes:",dict(hist),
      "unstarted",len(orders18)-sum(hist.values()),"proof directory",out,flush=True)
```

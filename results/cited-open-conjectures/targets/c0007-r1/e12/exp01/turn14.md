```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes, shutil, subprocess
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# The two remaining s=26 profiles each force one 12-set T. Pin its
# entire colouring, not just its edge count, before spending any slack.
# Every other nonempty pair has ONE double, so its exact excess is
# (p-1)(q-1) plus the blue intergroup edges outside the p-by-q rectangle.
start=monotonic()
V=range(25)
pairs=list(combinations(range(12),2))
repm=[0x55295ebb415c780,0x55295ebbc11c780,0x55295ebbc15c780,
      0x5aa8aaafc156780,0x115295ebba15c680]
profiles=[
    [(0,3),(0,3),(1,2),(1,3),(2,3)],
    [(1,3),(1,3),(0,2),(0,3),(1,2)]
]
cpp=r'''
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned;
const U ALL=(1u<<25)-1;
U G[25],pre[25],shared[25],tw[25];int ord[25],slack,nodes;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
bool dfs(int n,U used,U rows1,U rows3,U blocked,int di,int dout,U near,U elig){
    if(++nodes>500000)return false;
    if(n==25)return true;
    U opts=ALL^used;
    while(opts&&nodes<=500000){
        int v=ct(opts);U vv=bit(v);opts&=~(vv|tw[v]);
        U fut=ALL^(used|vv),N=G[v]&used,r2=N&rows1,nbk=blocked,early=N;
        if(early){int i=0;while(!(early&bit(ord[i])))++i;early^=bit(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>slack)continue;
        if(r2){
            int t=n-1;while(!(r2&bit(ord[t])))--t;
            nbk|=N&pre[ord[t]];r2^=bit(ord[t]);
        }
        U last=r2&rows3;
        if(last&&((last&(last-1))||(N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>slack)continue;
        U share=G[v]&near;
        int ol=dout+(n>=1&&!N)+(n>=1&&n<=23&&!(share&fut));
        if(ol>slack)continue;
        U s=0;for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)s|=bit(x);}
        ol+=(n>=2&&n<=23&&!s);if(ol>slack)continue;
        if(s){int i=0;while(!(s&bit(ord[i])))++i;s^=bit(ord[i]);}
        if(s&rows1)continue;
        ol+=pc(elig&N&~(rows1|s))+(n>=2&&n<=22&&!(G[v]&fut));
        if(ol>slack)continue;
        U u=used|vv,x1=rows1|N,x3=rows3|r2;
        ord[n]=v;pre[v]=used;shared[v]=share;int dead=0;
        for(U q=u&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]),need=(rank<24&&!(x1&bit(x)))+(rank<22);
            int raw=pc(G[x]&fut),over=pc(shared[x]&fut);
            dead+=max(0,need-raw);
            if(n>=3)dead+=max(0,min(need,raw)-over);
            if(dead+loss>slack)break;
        }
        if(dead+loss>slack)continue;
        if(dfs(n+1,u,x1,x3,nbk,loss,ol,near|G[v],elig|((n>=2&&n<=22)?vv:0)))return true;
    }
    return false;
}
extern "C" int check(U *a,int e,int *out){
    copy(a,a+25,G);slack=90-e;nodes=0;
    for(int i=0;i<25;++i){tw[i]=0;for(int j=i+1;j<25;++j)
        if(!((G[i]^G[j])&~(bit(i)|bit(j))))tw[i]|=bit(j);}
    if(dfs(0,0,0,0,0,0,0,0,0)){copy(ord,ord+25,out);return 1;}
    return nodes>500000?-1:0;
}
'''
F=10**8
def cliques(A,k):
    def rec(m,t,k):
        if not k:
            yield t;return
        while m.bit_count()>=k:
            l=m&-m;m^=l;v=l.bit_length()-1
            yield from rec(m&A[v],t+(v,),k-1)
    return rec((1<<25)-1,(),k)

def run(ends,R,i,j,budget_time,order):
    g,h=ends[0]
    T=list(range(5*g,5*g+5))+list(range(5*h,5*h+5))+[20,21]
    a=sorted(set(R[j])-{i})
    c=sorted(set(R[i])-{j})
    d=sorted(set(range(12))-{i,j}-set(a)-set(c))
    perm=dict(zip(T,a+[i]+c+[j]+d))
    assert len(set(perm.values()))==12
    eb=66-R.number_of_edges()
    base=47+eb
    C=[];P=IDPool();X={};free=[]
    for u,v in combinations(V,2):
        if u in perm and v in perm:x=-F if R.has_edge(perm[u],perm[v]) else F
        elif v<20:
            x=F if u//5==v//5 else -F if u%5==4 or v%5==4 else P.id()
        elif u<20 and u%5==4:x=F if u//5 in ends[v-20] else -F
        else:x=P.id()
        X[u,v]=X[v,u]=x
        if abs(x)!=F:free.append(x)
    def clause(ls):
        c=set(ls)
        if F in c or any(-x in c for x in c):return
        c.discard(-F);C.append(list(c))
    def card(ls,k,atleast,gate=None):
        k-=ls.count(F)
        v=[x for x in ls if abs(x)!=F]
        if (atleast and k<=0) or (not atleast and k>=len(v)):return
        if (atleast and k>len(v)) or (not atleast and k<0):
            C.append([] if gate is None else [-gate]);return
        enc=(CardEnc.atleast if atleast else CardEnc.atmost)(
            v,bound=k,vpool=P,encoding=EncType.seqcounter).clauses
        C.extend(enc if gate is None else [[-gate]+c for c in enc])
    for t in combinations(V,5):clause([X[p] for p in combinations(t,2)])
    for gg in range(4):
        for t in combinations(list(range(5*gg,5*gg+5))+list(range(20,25)),6):
            clause([-X[p] for p in combinations(t,2)])
    for v in set(V)-set(T):card([X[u,v] for u in T],42-eb,False)
    # A global degree-six vertex has a degree-six blue neighbour. Root
    # replacement also imposes the matching root's degree on every singleton.
    heavy=[]
    for v in V:
        ls=[X[u,v] for u in V if u!=v]
        card(ls,max(6,4+sum(v//5 in e for e in ends)) if v<20 else 6,True)
        t=P.id();heavy.append(t)
        card(ls,7,True,t);card(ls,6,False,-t)
    for v in V:
        alts=[heavy[v]]
        for u in V:
            if u==v or X[u,v]==-F:continue
            if X[u,v]==F:alts.append(-heavy[u]);continue
            t=P.id();alts.append(t)
            C.extend([[-t,-heavy[u]],[-t,X[u,v]]])
        clause(alts)
    # Sort interchangeable rows. Within pinned blocks, only use true
    # twins of the induced pinned graph. This is a restriction of a single
    # lexicographic minimization of D-incidences followed by block matrices.
    for gg in range(4):
        groups={}
        for u in range(5*gg,5*gg+4):
            key=tuple(X[u,v] for v in T if v//5!=gg) if gg in (g,h) else ()
            groups.setdefault(key,[]).append(u)
        cols=list(range(20,25))+[u for u in range(20) if u//5!=gg and u%5!=4]
        for group in groups.values():
            for u,v in zip(group,group[1:]):
                pr=F
                for w in cols:
                    x,y=X[u,w],X[v,w]
                    clause([-pr,-x,y])
                    nxv=P.id()
                    clause([-pr,-x,-y,nxv]);clause([-pr,x,y,nxv]);pr=nxv
    cost=[]
    for z in range(20,25):
        a,b=ends[z-20]
        for u in range(20):
            if u%5!=4 and u//5 not in (a,b):cost.append(X[u,z])
        if z<22:continue
        th=[]
        for gg in (a,b):
            red=[-X[5*gg+i,z] for i in range(4)]
            clause(red)
            vv=[]
            for k in (2,3,4):
                t=P.id()
                for S in combinations(red,k):clause([-x for x in S]+[t])
                for S in combinations(red,5-k):clause(list(S)+[-t])
                vv.append(t)
            th.append(vv)
        for x in th[0]:
            for y in th[1]:
                v=P.id();C.extend([[-v,x],[-v,y],[-x,-y,v]]);cost.append(v)
    for gg,hh in combinations(range(4),2):
        ep=(gg,hh)
        if ep==ends[0]:continue
        z=20+ends.index(ep) if ep in ends else None
        for u in range(5*gg,5*gg+4):
            for v in range(5*hh,5*hh+4):
                y=X[u,v]
                if z is None:cost.append(y);continue
                l,r=X[u,z],X[v,z];t=P.id()
                C.extend([[l,r,y],[-y,-l,t],[-y,-r,t],[-t,y],[-t,l,r]])
                cost.append(t)
    cost.extend(X[u,v] for u,v in combinations(range(20,25),2) if (u,v)!=(20,21))
    assert all(0<x<F for x in cost)
    card(cost,90-base,False);card(cost,89-base,True)
    result=Counter();until=monotonic()+budget_time
    with Solver(name="cadical195",bootstrap_with=C) as S:
        while monotonic()<until:
            S.conf_budget(18000)
            ok=S.solve_limited()
            if ok is None:result["conflict limit"]+=1;break
            if not ok:result["exhausted"]+=1;break
            pos={x for x in S.get_model() if x>0}
            A=[sum(1<<j for j in V if j!=i and (X[i,j]==F or X[i,j] in pos)) for i in V]
            E=sum(x.bit_count() for x in A)//2
            assert E in (89,90) and E==base+sum(x in pos for x in cost)
            bb=list(cliques(A,6))
            if bb:
                for t in bb:S.add_clause([-X[p] for p in combinations(t,2) if X[p]!=F])
                result["K6"]+=1;continue
            out=(ctypes.c_int*25)()
            ans=order((ctypes.c_uint*25)(*A),E,out)
            if ans==1:
                o=list(out)
                rc=sum(all(not(A[i]>>j&1) for i,j in combinations(t,2)) for t in combinations(o,5))
                ap=sum(all(A[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                       for a,b,c,d,e,f in combinations(o,6))
                assert not rc and not ap
                print("VERIFIED",E,"red K5",rc,"blue AP6",ap,"ordered blue rows",
                      *[hex(sum((A[i]>>v&1)<<j for j,v in enumerate(o))) for i in o],flush=True)
                raise SystemExit
            result[(E,"no order" if ans==0 else "order UNKNOWN")]+=1
            S.add_clause([-x if x in pos else x for x in free])
        else:result["time limit"]+=1
    return result

jobs=[]
for k,m in enumerate(repm):
    G=nx.Graph();G.add_nodes_from(range(12))
    G.add_edges_from(p for t,p in enumerate(pairs) if m>>t&1)
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    for i in G:
        for j in G[i]:
            if len(G[i])==len(G[j])==5 and (i,j)==min((p[i],p[j]) for p in aut):
                jobs.append((k,G,i,j))
print("Directed rooted 12-set orbits per shape:",dict(Counter(k for k,G,i,j in jobs)),flush=True)
with TemporaryDirectory(prefix="anchor_one_twelve_") as tmp:
    p=Path(tmp);(p/"o.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-shared","-fPIC","o.cpp","-o","o.so"],cwd=p,check=True)
    order=ctypes.CDLL(str(p/"o.so")).check
    order.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
    stats=[Counter(),Counter()]
    incomplete=[[],[]]
    for ix,(k,G,i,j) in enumerate(jobs):
        for h,ends in enumerate(profiles):
            left=255-(monotonic()-start)
            if left<1:incomplete[h].append((ix,"unattempted"));continue
            ans=run(ends,G,i,j,min(8,max(1.0,left/(2*(len(jobs)-ix)-h))),order)
            stats[h].update(ans)
            if not ans["exhausted"] or any(ans[E,"order UNKNOWN"] for E in (89,90)):
                incomplete[h].append((ix,str(dict(ans))))
    for h in range(2):
        print("profile",profiles[h],"combined results",dict(stats[h]),"unresolved",incomplete[h],flush=True)
```

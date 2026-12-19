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

# Finish the six one-12-set jobs left by turn 14. Separate budgets so an
# unfinished 90 search cannot obscure an exhaustive 89 result. Learn a
# stronger clause whenever deleting optional blue edges still leaves a
# graph admitting no AP6-free order. Such a clause is monotone and applies
# to every completion, regardless of its budget.
start=monotonic()
V=range(25)
endslist=[[(0,3),(0,3),(1,2),(1,3),(2,3)],
          [(1,3),(1,3),(0,2),(0,3),(1,2)]]
G=nx.Graph()
G.add_nodes_from(range(12))
G.add_edges_from(p for t,p in enumerate(combinations(range(12),2)) if 0x55295ebbc15c780>>t&1)
aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
root=[(i,j) for i in G for j in G[i] if len(G[i])==len(G[j])==5 and
      (i,j)==min((p[i],p[j]) for p in aut)]
assert len(root)==3

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using U=unsigned;
constexpr U ALL=(1u<<25)-1;
U g[25],pre[25],shared[25],tw[25],T; int ord[25],slack,N,nodes,limit;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U b(int i){return 1u<<i;}
bool dfs(int n,U used,U r1,U r3,U blocked,int di,int dout,U near,U elig){
    if(++nodes>limit)return false;
    if(n==N)return true;
    U opts=T^used;
    while(opts&&nodes<=limit){
        int v=ct(opts);U vv=b(v);opts&=~(vv|tw[v]);
        U fut=T^(used|vv),ng=g[v]&used,r2=ng&r1,bk=blocked,early=ng;
        if(early){int i=0;while(!(early&b(ord[i])))++i;early^=b(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>slack)continue;
        if(r2){
            int i=n-1;while(!(r2&b(ord[i])))--i;
            bk|=ng&pre[ord[i]];r2^=b(ord[i]);
        }
        U last=r2&r3;
        if(last&&((last&(last-1))||(ng&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>slack)continue;
        U share=g[v]&near;
        int ol=dout+(n>=1&&!ng)+(n>=1&&n<=N-2&&!(share&fut));
        if(ol>slack)continue;
        U s=0;for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)s|=b(x);}
        ol+=(n>=2&&n<=N-2&&!s);if(ol>slack)continue;
        if(s){int i=0;while(!(s&b(ord[i])))++i;s^=b(ord[i]);}
        if(s&r1)continue;
        ol+=pc(elig&ng&~(r1|s))+(n>=2&&n<=N-3&&!(g[v]&fut));
        if(ol>slack)continue;
        U used2=used|vv,x1=r1|ng,x3=r3|r2;
        ord[n]=v;pre[v]=used;shared[v]=share;int dead=0;
        for(U q=used2&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]),need=(rank<N-1&&!(x1&b(x)))+(rank<N-3);
            int raw=pc(g[x]&fut),over=pc(shared[x]&fut);
            dead+=max(0,need-raw);
            if(n>=3)dead+=max(0,min(need,raw)-over);
            if(dead+loss>slack)break;
        }
        if(dead+loss>slack)continue;
        if(dfs(n+1,used2,x1,x3,bk,loss,ol,near|g[v],
               elig|((n>=2&&n<=N-3)?vv:0)))return true;
    }
    return false;
}
int check(U mask,int maxnodes){
    T=mask;N=pc(T);assert(N>=6);int e=0;
    for(U q=T;q;q&=q-1)e+=pc(g[ct(q)]&T);
    slack=4*N-10-e/2;if(slack<0)return 0;
    nodes=0;limit=maxnodes;
    for(int i=0;i<25;++i){tw[i]=0;for(int j=i+1;j<25;++j)
        if(!((g[i]^g[j])&T&~(b(i)|b(j))))tw[i]|=b(j);}
    if(dfs(0,0,0,0,0,0,0,0,0))return 1;
    return nodes>limit?-1:0;
}
extern "C" int run(U* graph,U* fixed,int*out,unsigned seed){
    copy(graph,graph+25,g);int f=check(ALL,700000);
    if(f==1){copy(ord,ord+25,out);return 1;}if(f<0)return -1;
    // Seek induced obstructions before deleting individual positive edges.
    // Unknowns merely forgo a stronger blocking clause.
    U mask=ALL;int drop=0;
    int vv[25];for(int i=0;i<25;++i)vv[i]=i;
    auto score=[&](int i){return 9*pc(g[i]&~fixed[i])-5*pc(g[i])+int((i*97u+seed*179u)%13);};
    stable_sort(vv,vv+25,[&](int a,int b){return score(a)>score(b);});
    for(int i=0;i<25&&i<7;++i){
        int v=vv[i];U sub=mask^b(v);
        if(check(sub,1400)==0){mask=sub;if(++drop==3)break;}
    }
    for(int i=0;i<25;++i)g[i]=(mask&b(i))?g[i]&mask:0;
    for(int k=0;k<8;++k){
        int j=(seed+43*k)%25;
        U r=g[j]&~fixed[j];if(!r)continue;
        int i=ct(r);g[i]^=b(j);g[j]^=b(i);
        if(check(mask,900)!=0){g[i]^=b(j);g[j]^=b(i);}
    }
    copy(g,g+25,graph);return 0;
}
'''
F=10**8
def bluecliques(A):
    def rec(m,t,k):
        if not k:
            yield t;return
        while m.bit_count()>=k:
            l=m&-m;m^=l;v=l.bit_length()-1
            yield from rec(m&A[v],t+(v,),k-1)
    return rec((1<<25)-1,(),6)

def build(pro,rr):
    ends=endslist[pro];g,h=ends[0];i,j=root[rr]
    T=list(range(5*g,5*g+5))+list(range(5*h,5*h+5))+[20,21]
    a=sorted(set(G[j])-{i});c=sorted(set(G[i])-{j})
    perm=dict(zip(T,a+[i]+c+[j]+sorted(set(range(12))-{i,j}-set(a)-set(c))))
    P=IDPool();C=[];X={};free={}
    for u,v in combinations(V,2):
        if u in perm and v in perm:x=-F if G.has_edge(perm[u],perm[v]) else F
        elif v<20:x=F if u//5==v//5 else -F if u%5==4 or v%5==4 else P.id()
        elif u<20 and u%5==4:x=F if u//5 in ends[v-20] else -F
        else:x=P.id()
        X[u,v]=X[v,u]=x
        if abs(x)!=F:free[x]=(u,v)
    def clause(xs):
        c=set(xs)
        if F in c or any(-x in c for x in c):return
        c.discard(-F);C.append(list(c))
    def card(xs,k,lower,gate=F):
        k-=xs.count(F);xs=[x for x in xs if abs(x)!=F]
        if (lower and k<=0) or (not lower and k>=len(xs)):return
        if (lower and k>len(xs)) or (not lower and k<0):
            clause([-gate]);return
        cs=(CardEnc.atleast if lower else CardEnc.atmost)(xs,bound=k,vpool=P,encoding=EncType.seqcounter).clauses
        C.extend(cs if gate==F else [[-gate]+c for c in cs])
    for t in combinations(V,5):clause([X[p] for p in combinations(t,2)])
    for gg in range(4):
        for t in combinations(list(range(5*gg,5*gg+5))+list(range(20,25)),6):
            clause([-X[p] for p in combinations(t,2)])
    eb=66-G.number_of_edges()
    for v in set(V)-set(T):card([X[u,v] for u in T],42-eb,False)
    heavy=[]
    for v in V:
        xs=[X[v,u] for u in V if u!=v]
        card(xs,4+sum(v//5 in e for e in ends) if v<20 else 6,True)
        t=P.id();heavy.append(t);card(xs,7,True,t);card(xs,6,False,-t)
    for v in V:
        alts=[heavy[v]]
        for u in V:
            if u==v or X[u,v]==-F:continue
            if X[u,v]==F:alts.append(-heavy[u]);continue
            t=P.id();alts.append(t);C.extend([[-t,-heavy[u]],[-t,X[u,v]]])
        clause(alts)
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
                    x,y=X[u,w],X[v,w];clause([-pr,-x,y]);n=P.id()
                    clause([-pr,-x,-y,n]);clause([-pr,x,y,n]);pr=n
    cost=[]
    for z in range(20,25):
        a,b=ends[z-20]
        cost.extend(X[u,z] for u in range(20) if u%5!=4 and u//5 not in (a,b))
        if z<22:continue
        th=[]
        for gg in (a,b):
            red=[-X[5*gg+k,z] for k in range(4)];clause(red);vv=[]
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
    base=47+eb;tag=P.id()
    card(cost,90-base,False);card(cost,89-base,True)
    card(cost,89-base,False,-tag);card(cost,90-base,True,tag)
    # Allowed global renamings can transport learned *blue subgraph*
    # obstructions even when they do not preserve the lex-leader clauses.
    # Includes automorphisms of the pinned graph fixing both marked roots.
    inv={v:u for u,v in perm.items()};perms=[]
    for p in aut:
        if p[i]==i and p[j]==j:
            f=list(V)
            for u in T:f[u]=inv[p[perm[u]]]
            perms.append(f)
    for gg in (set(range(4))-{g,h}):
        f=list(V);f[5*gg],f[5*gg+1]=f[5*gg+1],f[5*gg];perms.append(f)
    maps=[{x:X[f[u],f[v]] for x,(u,v) in free.items()} for f in perms]
    assert all(0<y<F for m in maps for y in m.values())
    fx=[sum(1<<j for j in V if i!=j and X[i,j]==F) for i in V]
    return Solver(name="cadical195",bootstrap_with=C),free,X,tag,maps,fx

with TemporaryDirectory(prefix="one_core_cuts_") as tmp:
    p=Path(tmp);(p/"o.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-shared","-fPIC","o.cpp","-o","o.so"],cwd=p,check=True)
    lib=ctypes.CDLL(str(p/"o.so")).run
    us=ctypes.c_uint*25;ints=ctypes.c_int*25
    lib.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_int),ctypes.c_uint]
    jobs={(h,r):build(h,r) for h in range(2) for r in range(3)}
    for E in (89,90):
        for ix,((h,r),(sat,free,X,tag,maps,fx)) in enumerate(jobs.items()):
            st=Counter();fxc=us(*fx);out=ints();serial=0
            remaining=260-(monotonic()-start)
            cutoff=monotonic()+max(0,min(12,remaining) if E==89 else remaining/(6-ix))
            finished=False
            while monotonic()<cutoff:
                sat.conf_budget(30000)
                ans=sat.solve_limited(assumptions=[tag if E==90 else -tag])
                if ans is None:
                    st["SAT unknown"]+=1;break
                if not ans:
                    finished=True;break
                pos={x for x in sat.get_model() if x in free}
                A=fx.copy()
                for x in pos:
                    u,v=free[x];A[u]|=1<<v;A[v]|=1<<u
                assert sum(x.bit_count() for x in A)==2*E
                bb=list(bluecliques(A))
                if bb:
                    for t in bb:sat.add_clause([-X[p] for p in combinations(t,2) if X[p]!=F])
                    st["blue K6"]+=1;continue
                ac=us(*A);serial+=1
                f=lib(ac,fxc,out,serial)
                if f==1:
                    o=list(out)
                    rc=sum(all(not(A[i]>>j&1) for i,j in combinations(t,2)) for t in combinations(o,5))
                    ap=sum(all(A[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(o,6))
                    assert not rc and not ap
                    print("VERIFIED",E,rc,ap,"ordered blue rows",*[hex(sum(((A[i]>>v)&1)<<j for j,v in enumerate(o))) for i in o])
                    raise SystemExit
                if f<0:
                    st["order UNKNOWN"]+=1
                    sat.add_clause([-x if x in pos else x for x in free]);continue
                cut={x for x in pos if ac[free[x][0]]>>free[x][1]&1}
                st["no order"]+=1;st["blue literals removed"]+=len(pos)-len(cut)
                imgs={tuple(sorted(m[x] for x in cut)) for m in maps}
                for img in imgs:sat.add_clause([-x for x in img])
                st["monotone clauses"]+=len(imgs)
            print("E",E,"profile",h,"shape 2 roots",root[r],"exhausted",finished,
                  dict(st),"elapsed",round(monotonic()-start,1),flush=True)
    for sat,*_ in jobs.values():sat.delete()
```

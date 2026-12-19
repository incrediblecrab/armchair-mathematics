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

# Close the last three s=26 jobs using an additional necessary condition:
# any 90-edge avoider anchored at s=26 must be red-K5-saturated. Recolour
# a nonessential blue edge red. The AP condition is preserved, and the old
# anchor now has sum <=26. Every avoider has minimum sum >=26, so this
# would be an s=26 avoider at 89, already excluded across all four profiles.
# Encode a private 5-set for EVERY blue edge, not just for the paid extras.
start=monotonic()
V=range(25)
ep=list(combinations(V,2))
idx={p:k for k,p in enumerate(ep)}
five=[tuple(idx[p] for p in combinations(t,2)) for t in combinations(V,5)]
ends=[(1,3),(1,3),(0,2),(0,3),(1,2)]
R=nx.Graph()
R.add_nodes_from(range(12))
R.add_edges_from(p for t,p in enumerate(combinations(range(12),2)) if 0x55295ebbc15c780>>t&1)
aut=list(nx.isomorphism.GraphMatcher(R,R).isomorphisms_iter())
roots=[(i,j) for i in R for j in R[i] if len(R[i])==len(R[j])==5 and
       (i,j)==min((p[i],p[j]) for p in aut)]
assert roots==[(1,5),(1,9),(8,5)]

cpp=r'''
#include <algorithm>
using namespace std;
using U=unsigned;
U g[25],pre[25],share[25],twin[25],all;
int n,N,ord[25],nodes,lim;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
bool dfs(int k,U used,U r1,U r3,U blocked,U near,U elig){
    if(++nodes>lim)return false;
    if(k==N)return true;
    U opts=all^used;
    while(opts&&nodes<=lim){
        int v=ct(opts);U vv=bit(v);opts&=~(vv|twin[v]);
        U fut=all^(used|vv),ng=g[v]&used,r2=ng&r1,bk=blocked,early=ng;
        if(k&&!ng)continue;
        if(early){int i=0;while(!(early&bit(ord[i])))++i;early^=bit(ord[i]);}
        if(early&blocked)continue;
        if(k>=2&&!r2)continue;
        if(r2){
            int i=k-1;while(!(r2&bit(ord[i])))--i;
            bk|=ng&pre[ord[i]];r2^=bit(ord[i]);
        }
        U last=r2&r3;
        if(last&&((last&(last-1))||(ng&pre[ct(last)])))continue;
        if(k>=4&&!last)continue;
        U sh=g[v]&near;
        if(k>=1&&k<=N-2&&!(sh&fut))continue;
        U s=0;for(U q=early;q;q&=q-1){int x=ct(q);if(share[x]&fut)s|=bit(x);}
        if(k>=2&&k<=N-2&&!s)continue;
        if(s){int i=0;while(!(s&bit(ord[i])))++i;s^=bit(ord[i]);}
        if((s&r1)||(elig&ng&~(r1|s)))continue;
        if(k>=2&&k<=N-3&&!(g[v]&fut))continue;
        ord[k]=v;pre[v]=used;share[v]=sh;
        U use=used|vv,x1=r1|ng,x3=r3|r2;bool ok=true;
        for(U q=use&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]),need=(rank<N-1&&!(x1&bit(x)))+(rank<N-3);
            if(pc((k>=3?share[x]:g[x])&fut)<need){ok=false;break;}
        }
        if(ok&&dfs(k+1,use,x1,x3,bk,near|g[v],elig|((k>=2&&k<=N-3)?vv:0)))return true;
    }
    return false;
}
extern "C" int run(U*a,int n,int*out,int work){
    N=n;all=bit(n)-1;copy(a,a+n,g);nodes=0;lim=work;
    for(int i=0;i<n;++i){twin[i]=0;for(int j=i+1;j<n;++j)
        if(!((g[i]^g[j])&~(bit(i)|bit(j))))twin[i]|=bit(j);}
    if(dfs(0,0,0,0,0,0,0)){copy(ord,ord+n,out);return 1;}
    return nodes>lim?-1:0;
}
'''
F=10**8
def build(i,j):
    T=list(range(5,10))+list(range(15,20))+[20,21]
    a=sorted(set(R[j])-{i});b=sorted(set(R[i])-{j})
    perm=dict(zip(T,a+[i]+b+[j]+sorted(set(R)-{i,j}-set(a)-set(b))))
    P=IDPool();C=[];X={};free={}
    for u,v in ep:
        if u in perm and v in perm:x=-F if R.has_edge(perm[u],perm[v]) else F
        elif v<20:x=F if u//5==v//5 else -F if u%5==4 or v%5==4 else P.id()
        elif u<20 and u%5==4:x=F if u//5 in ends[v-20] else -F
        else:x=P.id()
        X[u,v]=X[v,u]=x
        if abs(x)!=F:free[x]=(u,v)
    def add(ls):
        if F not in ls:C.append([x for x in ls if x!=-F])
    def card(ls,k,lower,gate=F):
        k-=ls.count(F);v=[x for x in ls if abs(x)!=F]
        if (lower and k<=0) or (not lower and k>=len(v)):return
        if (lower and k>len(v)) or (not lower and k<0):
            add([-gate]);return
        cs=(CardEnc.atleast if lower else CardEnc.atmost)(v,bound=k,vpool=P,encoding=EncType.seqcounter).clauses
        C.extend(cs if gate==F else [[-gate]+c for c in cs])
    xs=[X[p] for p in ep]
    private=[set() for _ in ep];redclauses=set()
    for row in five:
        fixed=[u for u in row if xs[u]==F]
        if len(fixed)>1:continue
        vs=[u for u in row if abs(xs[u])!=F]
        mask=sum(1<<xs[u] for u in vs)
        if fixed:private[fixed[0]].add(mask)
        else:
            redclauses.add(tuple(xs[u] for u in vs))
            for u in vs:private[u].add(mask^(1<<xs[u]))
    C.extend(map(list,redclauses))
    aux={};demand=0
    for u,x in enumerate(xs):
        if x==-F or 0 in private[u]:continue
        terms=[];minimal=[]
        for m in sorted(private[u],key=int.bit_count):
            if any(k&m==k for k in minimal):continue
            minimal.append(m)
            if m.bit_count()==1:v=-(m.bit_length()-1)
            else:
                if m not in aux:
                    t=P.id();aux[m]=t
                    q=m
                    while q:
                        l=q&-q;q^=l;C.append([-t,-(l.bit_length()-1)])
                v=aux[m]
            terms.append(v)
        add([-x]+terms);demand+=1
    for gg in range(4):
        for t in combinations(list(range(5*gg,5*gg+5))+list(range(20,25)),6):
            add([-X[p] for p in combinations(t,2)])
    for v in set(V)-set(T):card([X[v,u] for u in T],5,False)
    heavy=[]
    for v in V:
        ls=[X[v,u] for u in V if u!=v]
        card(ls,4+sum(v//5 in e for e in ends) if v<20 else 6,True)
        t=P.id();heavy.append(t);card(ls,7,True,t);card(ls,6,False,-t)
    for v in V:
        alts=[heavy[v]]
        for u in V:
            if u==v or X[u,v]==-F:continue
            if X[u,v]==F:alts.append(-heavy[u]);continue
            t=P.id();alts.append(t);C.extend([[-t,-heavy[u]],[-t,X[u,v]]])
        add(alts)

    # The rooted-core group and the two free singleton groups all use the
    # same global edge priority. Hence their lex leaders have a simultaneous
    # representative even though some of these permutations do not commute.
    inv={v:u for u,v in perm.items()};perms=[]
    for p in aut:
        if p[i]==i and p[j]==j:
            f=list(V)
            for u in T:f[u]=inv[p[perm[u]]]
            perms.append(f)
    for gg in (0,2):
        for h in range(3):
            f=list(V);u=5*gg+h;f[u],f[u+1]=f[u+1],f[u];perms.append(f)
    seq=sorted(free,key=lambda x:(free[x][1]<20,free[x][1],free[x][0]))
    for f in perms:
        yy=[X[f[u],f[v]] for u,v in map(free.get,seq)]
        assert set(yy)==set(seq)
        prefix=F
        for x,y in zip(seq,yy):
            if x==y:continue
            add([-prefix,-x,y])
            nex=P.id();add([-prefix,-x,-y,nex]);add([-prefix,x,y,nex]);prefix=nex

    cost=[]
    for z in range(20,25):
        g,h=ends[z-20]
        cost.extend(X[u,z] for u in range(20) if u%5!=4 and u//5 not in (g,h))
        if z<22:continue
        th=[]
        for gg in (g,h):
            red=[-X[5*gg+k,z] for k in range(4)];add(red);vs=[]
            for k in (2,3,4):
                t=P.id()
                for s in combinations(red,k):add([-x for x in s]+[t])
                for s in combinations(red,5-k):add(list(s)+[-t])
                vs.append(t)
            th.append(vs)
        for x in th[0]:
            for y in th[1]:
                v=P.id();C.extend([[-v,x],[-v,y],[-x,-y,v]]);cost.append(v)
    for g,h in combinations(range(4),2):
        if (g,h)==ends[0]:continue
        z=20+ends.index((g,h)) if (g,h) in ends else None
        for u in range(5*g,5*g+4):
            for v in range(5*h,5*h+4):
                y=X[u,v]
                if z is None:cost.append(y);continue
                l,r=X[u,z],X[v,z];t=P.id()
                C.extend([[l,r,y],[-y,-l,t],[-y,-r,t],[-t,y],[-t,l,r]]);cost.append(t)
    cost.extend(X[u,v] for u,v in combinations(range(20,25),2) if (u,v)!=(20,21))
    k=90-(47+66-R.number_of_edges())
    card(cost,k,True);card(cost,k,False)
    return C,X,free,demand,len(aux)

def cliques(A,k):
    def rec(m,t,k):
        if not k:yield t;return
        while m.bit_count()>=k:
            l=m&-m;m^=l;v=l.bit_length()-1
            yield from rec(m&A[v],t+(v,),k-1)
    return rec((1<<len(A))-1,(),k)

with TemporaryDirectory(prefix="s26_private_fives_") as tmp:
    p=Path(tmp);(p/"o.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-shared","-fPIC","o.cpp","-o","o.so"],cwd=p,check=True)
    order=ctypes.CDLL(str(p/"o.so")).run
    order.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_int]
    out=(ctypes.c_int*25)()
    # Independent exhaustive regression: every ordered 7-vertex graph of
    # extremal size (18 edges), quotient by isomorphism, direct 7! orders.
    from itertools import permutations
    v7=range(7);e7=list(combinations(v7,2));seen=set();ct=Counter()
    for missing in combinations(e7,3):
        vs=set(u for e in missing for u in e);vs0=sorted(vs)
        canon=min(tuple(sorted(tuple(sorted((f[vs0.index(i)],f[vs0.index(j)]))) for i,j in missing))
                  for f in permutations(range(len(vs))))
        if canon in seen:continue
        seen.add(canon);A=[127^(1<<i) for i in v7]
        for i,j in missing:A[i]^=1<<j;A[j]^=1<<i
        direct=any(not any(all(A[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(o,6)) for o in permutations(v7))
        ans=order((ctypes.c_uint*7)(*A),7,out,100000)
        assert ans==int(direct)
        ct[ans]+=1
    print("7-vertex extremal-graph order regression (no/yes isotypes)",dict(ct),flush=True)

    for ix,rr in enumerate(roots):
        C,X,free,demand,terms=build(*rr)
        fixed=[sum(1<<u for u in V if u!=v and X[u,v]==F) for v in V]
        st=Counter();done=False;expiry=monotonic()+max(0,(266-(monotonic()-start))/(3-ix))
        with Solver(name="cadical195",bootstrap_with=C) as S:
            while monotonic()<expiry:
                S.conf_budget(60000)
                ans=S.solve_limited()
                if ans is None:
                    st["conflict slices"]+=1;continue
                if not ans:done=True;break
                pos={x for x in S.get_model() if x in free};A=fixed.copy()
                for x in pos:
                    u,v=free[x];A[u]|=1<<v;A[v]|=1<<u
                assert sum(r.bit_count() for r in A)==180
                bb=list(cliques(A,6))
                if bb:
                    for t in bb:S.add_clause([-X[p] for p in combinations(t,2) if X[p]!=F])
                    st["blue-K6 models"]+=1;continue
                if st["no order"]<3:
                    priv=set()
                    for row in five:
                        blue=[p for p in row if A[ep[p][0]]>>ep[p][1]&1]
                        assert blue
                        if len(blue)==1:priv.add(blue[0])
                    assert len(priv)==90
                ans=order((ctypes.c_uint*25)(*A),25,out,1800000)
                if ans==1:
                    o=list(out)
                    rc=sum(all(not(A[i]>>j&1) for i,j in combinations(t,2)) for t in combinations(o,5))
                    ap=sum(all(A[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(o,6))
                    assert not rc and not ap
                    print("VERIFIED E=90 redK5=0/53130 blueAP6=0/177100, ordered blue rows:",
                          *[hex(sum((A[i]>>v&1)<<j for j,v in enumerate(o))) for i in o],flush=True)
                    raise SystemExit
                st["no order" if ans==0 else "order UNKNOWN"]+=1
                S.add_clause([-x for x in pos])  # exact budget, fixed set of blue constants
        print("E=90 s=26 profile with doubles 13,13,02,03,12; roots",rr,
              "private-clause demands",demand,"distinct private terms",terms,
              "SAT exhausted",done,"results",dict(st),"elapsed",round(monotonic()-start,1),flush=True)
```

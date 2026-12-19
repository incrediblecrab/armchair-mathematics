```python
import ctypes as ct
import subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# In the remaining degree-7 case let h have degree 6 in R.
# T=N_R(h), X=N(g)-N(h). There are 6 T vertices and 6 or 7 X vertices.
# A common neighbor, if present, is guarded whenever either root stays.
# Do NOT require every component of S to have a neighbor in X.
src=r'''
#include <algorithm>
#include <array>
using G=std::array<unsigned,12>;
unsigned b(int i){return 1u<<i;}
#define EACH(i,m) for(unsigned _##i=(m);_##i;_##i&=_##i-1) for(int i=__builtin_ctz(_##i),z##i=1;z##i;z##i=0)
bool path(const G&H,int v,unsigned av,int k){
    unsigned a=av&H[v];if(k==1)return a;
    EACH(w,a)if(path(H,w,av&~(H[v]|b(w)),k-1))return true;
    return false;
}
bool bad(const G&H,int z){
    unsigned old=b(z)-1;
    if(path(H,z,old,5))return true;
    EACH(w,H[z]){
        unsigned a=old&~(H[w]|b(w));
        if(path(H,z,a,4))return true;
        EACH(v,H[w]&old&~H[z])if(path(H,z,a&~(H[v]|b(v)),3))return true;
    }
    return false;
}
G add(G H,int z,unsigned A){EACH(i,A)H[i]|=b(z);H[z]=A;return H;}
extern "C" void calc(const unsigned *rows,unsigned char *single,unsigned char *pair){
    G H{};std::copy(rows,rows+7,H.begin());
    for(unsigned a=0;a<128;a++){
        G J=add(H,9,a|b(7));single[a]=!bad(J,9);
    }
    for(unsigned a=0;a<128;a++)if(single[a]){
        G J=add(H,9,a|b(7));
        for(unsigned c=a;c<128;c++)if(single[c])
            for(int q=0;q<2;q++){
                int f=0;
                for(int e=0;e<2;e++){
                    G K=add(J,10,c|b(7+q)|(e?b(9):0));
                    if(!bad(K,10))f|=1<<e;
                }
                pair[q*16384+128*a+c]=pair[q*16384+128*c+a]=f;
            }
    }
}
'''
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def hard(H,C):
    while C.bit_count()>1:
        D={v:(H[v]|1<<v)&C for v in bits(C)}
        v=next((v for v in D if any(w!=v and not D[v]&~D[w] for w in D)),None)
        if v is None:return True
        C^=1<<v
    return False

def probe(lib,H,C,comps,deadline):
    single=(ct.c_ubyte*128)()
    tab=(ct.c_ubyte*32768)()
    lib.calc((ct.c_uint*7)(*H),single,tab)
    V=IDPool()
    D=[m|1<<i for i,m in enumerate(H)]
    clauses=[]
    types=[(q,A) for q in range(2) for A in range(128)
           if single[A] and A.bit_count()<6+q]
    cap=[7-a.bit_count() for a in H]
    K={}
    for q,A in types:
        upper=min([6+q]+[cap[i]-(q==0) for i in bits(A)])
        K[q,A]=[V.id() for _ in range(max(0,upper))]
    types=[t for t in types if K[t]]
    sides=[[t for t in types if t[0]==q] for q in (0,1)]
    def atmost(xs,k):
        if k<0:clauses.append([])
        elif k<len(xs):
            clauses.extend(CardEnc.atmost(xs,k,vpool=V,encoding=EncType.seqcounter).clauses)
    for ks in K.values():
        clauses.extend([-b,a] for a,b in zip(ks,ks[1:]))
    for q,side in enumerate(sides):
        xs=[x for t in side for x in K[t]]
        atmost(xs,6+q)
        clauses.extend(CardEnc.atleast(xs,6,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in range(7):
        atmost([x for t in types if t[1]>>i&1 for x in K[t]],cap[i])
        atmost([x for t in sides[0] if t[1]>>i&1 for x in K[t]],cap[i]-1)
    for c in comps:
        clauses.append([K[t][0] for t in sides[0] if t[1]&c])
    flags={}
    for k,t in enumerate(types):
        q,A=t
        for u in types[k:]:
            p,B=u
            f=tab[(q!=p)*16384+128*A+B]
            if ((A.bit_count()+2>(6 if q==p==0 else 7)) or
                (B.bit_count()+2>(6 if p==q==0 else 7))):
                f&=1
            flags[t,u]=flags[u,t]=f
            if not f:
                if t!=u:clauses.append([-K[t][0],-K[u][0]])
                elif len(K[t])>=2:clauses.append([-K[t][1]])
    E={(v,r):V.id() for v in bits(C) for r in bits(C&~D[v])}
    for v in bits(C):
        clauses.append([e for (w,r),e in E.items() if w==v])
    for (v,r),e in E.items():
        safe=C&~D[v]
        Q=1<<r
        while True:
            z=Q
            for i in bits(Q):z|=H[i]&safe
            if z==Q:break
            Q=z
        if not hard(H,Q):
            for side in sides:
                clauses.append([-e]+[K[t][0] for t in side if t[1]&Q and not(t[1]>>v&1)])
        for w in bits(C&D[v]):
            clauses.append([-e]+[E[w,z] for z in bits(C&D[r]&~D[w])])
        for W in types:
            if W[1]>>v&1 and not (C&D[r]&~W[1]):
                clauses.append([-e,-K[W][0]])
    # Land w in S or on a vertex of either pool. Release a root to Y;
    # if no S-reply is safe, the robber must flee into Y's pool. On reset
    # w may enter any guaranteed S-neighbor. The opposite root never moves.
    for r in bits(C):
        starts={v:e for (v,z),e in E.items() if z==r}
        for w in list(bits(C))+types:
            if isinstance(w,int):
                foot=D[w]
                origins=[e for v,e in starts.items() if foot>>v&1]
                extra=[]
            else:
                foot=w[1]
                origins=[e for v,e in starts.items() if foot>>v&1]
                extra=[-K[w][0]]
            if not origins:continue
            a=V.id()
            clauses.extend([-e,*extra,a] for e in origins)
            remaining=C&D[r]&~foot
            for side in sides:
                esc=[t for t in side if (t[1]>>r&1)
                     and ((not (t[1]>>w&1)) if isinstance(w,int) else flags[t,w]&1)
                     and all(t[1]&C&~D[p] for p in bits(C&foot))]
                for Y in side:
                    if remaining&~Y[1]:continue
                    exits=[]
                    for t in esc:
                        j=int(t==Y or t==w)
                        if flags[t,Y]&1 and len(K[t])>j:
                            exits.append(K[t][j])
                    clauses.append([-a,-K[Y][0],*exits])
    # Lazy degree cuts count all neighbors forced by P6, including cross
    # edges and repeated footprints. The cut is valid for every completion.
    with Solver(name="cadical195",bootstrap_with=clauses) as sol:
        cuts=0
        while time.monotonic()<deadline:
            sol.conf_budget(3000)
            res=sol.solve_limited()
            if res is None:continue
            if not res:return "UNSAT",cuts,None
            pos={v for v in sol.get_model() if v>0}
            L=[t for t in types for x in K[t] if x in pos]
            assert len([1 for t in L if not t[0]])==6
            violated=False
            for t in set(L):
                for internal in ([True,False] if not t[0] else [False]):
                    nb=[u for u in L if (not internal or u[0]==0) and flags[t,u]==2]
                    bound=(6 if internal else 7)-1-t[1].bit_count()+int(flags[t,t]==2)
                    if len(nb)<=bound:continue
                    selected=Counter(nb[:bound+1])
                    selected[t]=max(1,selected[t])
                    sol.add_clause([-K[u][j-1] for u,j in selected.items()])
                    violated=True;cuts+=1
            if not violated:return "SAT",cuts,L
    return "UNKNOWN",cuts,None

priority=set("Fhc?? Fhc?G FaOGg FhEG? FHHGg FhoW? Fh_gG Fpa?g FLJK? F_{PG FhDIO FhEIG FhEK_ FhMK? FxOY? FhELO FhEMG FhEM_ FhMIG FhNK? FhcYG FhdM? FhdU? Fhf_O Fhfc? FlO[O FlgGg FpUK_ FF}@G FMohg FhEJW FhMJG FhUk_ FhdQW Fhf_g FlBHo FxeHO FhFJW FpTz? Frq_w FsW|_ FDh}o FlUg?".split())
with tempfile.TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp);(p/"pair.cpp").write_text(src)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(p/"pair.cpp"),"-o",str(p/"pair.so")],check=True)
    lib=ct.CDLL(str(p/"pair.so"))
    templates=[]
    for G in nx.graph_atlas_g():
        if len(G)!=7:continue
        if any(nx.is_isomorphic(G.subgraph(set(G)-{i}),nx.path_graph(6)) for i in G):continue
        H=tuple(sum(1<<j for j in G[i]) for i in G)
        comps=[sum(1<<i for i in c) for c in nx.connected_components(G)]
        cs=[c for c in comps if hard(H,c)]
        if cs:
            assert len(cs)==1
            name=nx.to_graph6_bytes(G,header=False).strip().decode()
            templates.append((name,H,cs[0],comps))
    assert len(templates)==485
    templates.sort(key=lambda t:(t[0] not in priority,len(t[3])==1,t[0]))
    end=time.monotonic()+267
    counts=Counter();sat=[];unknown=[];cuts=0;done=[]
    for name,H,C,comps in templates:
        now=time.monotonic()
        if now>=end-2:break
        state,k,L=probe(lib,H,C,comps,min(end,now+(4 if name in priority else 1.5)))
        counts[state]+=1;cuts+=k;done.append(name)
        if state=="SAT":
            sat.append(name)
            if len(sat)<=5:print("Relaxed two-pool witness",name,L,flush=True)
        if state=="UNKNOWN":unknown.append(name)
        if len(done)%50==0:print("Processed",len(done),dict(counts),flush=True)
    print("S templates processed:",len(done),"/485",dict(counts),"forced-degree cuts:",cuts)
    print("SAT:",sat,"UNKNOWN:",unknown,"unprocessed among the 43 prioritized:",sorted(priority-set(done)),flush=True)
```

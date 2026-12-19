```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess, time
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Joint necessity from BOTH residuals. Write T=N_R(h) (six vertices),
# X=N(g)\N(h) (six or seven vertices), S=R-N_R[h] (seven vertices).
# Then S+T+h and S+X+g must each resist two cops, but their degrees
# into S consume a single shared capacity. Ignore any common neighbor
# of g,h, which can only relax the S-degree constraints.
native=r'''
#include <array>
#include <algorithm>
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
extern "C" void calc(int s,const unsigned *rows,unsigned char *single,unsigned char *pair){
    G H{};std::copy(rows,rows+s,H.begin());
    for(unsigned a=0;a<b(s);a++){
        auto J=add(H,s+1,a|b(s));
        single[a]=!bad(J,s+1)&&!path(J,s+1,b(s)-1,4);
        // Here h is already in J, so the explicit endpoint test is redundant.
    }
    for(unsigned a=0;a<b(s);a++)if(single[a]){
        auto J=add(H,s+1,a|b(s));
        for(unsigned c=a;c<b(s);c++)if(single[c]){
            int flags=0;
            for(int e=0;e<2;e++){
                auto K=add(J,s+2,c|b(s)|(e?b(s+1):0));
                if(!bad(K,s+2))flags|=1<<e;
            }
            pair[a*b(s)+c]=pair[c*b(s)+a]=flags;
        }
    }
}
'''
def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b

def hard(H,C):
    while C.bit_count()>1:
        D={v:(H[v]|1<<v)&C for v in bits(C)}
        v=next((v for v in D if any(w!=v and not D[v]&~D[w] for w in D)),None)
        if v is None:return True
        C^=1<<v
    return False

def joint(lib,H,C,components,seconds):
    s=len(H);size=1<<s
    single=(ct.c_ubyte*size)(); tab=(ct.c_ubyte*(size*size))()
    lib.calc(s,(ct.c_uint*s)(*H),single,tab)
    V=IDPool()
    D=[m|1<<i for i,m in enumerate(H)]
    clauses=[]
    byside=[]
    def atmost(xs,k):
        if k<0:clauses.append([])
        elif k<len(xs):
            clauses.extend(CardEnc.atmost(xs,k,vpool=V,encoding=EncType.seqcounter).clauses)
    for side,cap in enumerate((6,7)):
        types=[A for A in range(size) if single[A] and A.bit_count()<cap]
        # Counts truncated at two. Omitting unneeded third and later copies
        # relaxes every cardinality bound and preserves all obligations below.
        K={A:(V.id(),V.id()) for A in types}
        byside.append(K)
        for A,(x,y) in K.items():clauses.append([-y,x])
        atmost([x for k in K.values() for x in k],cap)
        if side==0:
            for i in range(s):
                atmost([x for A,k in K.items() if A>>i&1 for x in k],6-H[i].bit_count())
        for comp in components:
            clauses.append([k[0] for A,k in K.items() if A&comp])
        def pair(A,B):
            flags=tab[A*size+B]
            if max(A.bit_count(),B.bit_count())+2>cap:flags&=1
            return flags
        for j,A in enumerate(types):
            for B in types[j:]:
                if not pair(A,B):
                    clauses.append([-K[A][1]] if A==B else [-K[A][0],-K[B][0]])
        # E[v,r] is necessary evasion from (root,v), whose robber is
        # confined to C whenever the root cop stays there.
        E={(v,r):V.id() for v in bits(C) for r in bits(C&~D[v])}
        for v in bits(C):
            clauses.append([E[v,r] for r in bits(C&~D[v])])
        for (v,r),e in E.items():
            safe=C&~D[v]
            Q=1<<r
            while True:
                q=Q
                for i in bits(Q):q|=H[i]&safe
                if q==Q:break
                Q=q
            if hard(H,Q)==False:
                # v can stay: unless there is a possible unguarded exit
                # into T (resp. X), the other cop wins in this component.
                clauses.append([-e]+[K[A][0] for A in types if A&Q and not(A>>v&1)])
            for w in bits(C&D[v]):
                clauses.append([-e]+[E[w,q] for q in bits(C&D[r]&~D[w])])
            for W in types:
                if W>>v&1 and not (C&D[r]&~W):
                    clauses.append([-e,-K[W][0]])
        # Compute constraints once per landing pair (w,r), not per v.
        for w in bits(C):
            for r in bits(C):
                states=[e for (v,z),e in E.items() if z==r and D[v]>>w&1]
                if not states:continue
                active=V.id()
                clauses.extend([-e,active] for e in states)
                rem=C&D[r]&~D[w]
                esc=[A for A in types if A>>r&1 and not A>>w&1 and
                     all(A&C&~D[p] for p in bits(C&D[w]))]
                for Y in types:
                    if rem&~Y:continue
                    clauses.append([-active,-K[Y][0]]+
                                   [K[A][int(A==Y)] for A in esc if pair(A,Y)&1])
        # Mixed landing (W,Y) with both cops moving onto root-neighbors.
        # Return the root guard next turn; the mobile cop can move from W
        # to any p in W. Intertype edges forced by P6 are guaranteed threats.
        for r in bits(C):
            states={v:e for (v,z),e in E.items() if z==r}
            if not states:continue
            for W in types:
                origins=[e for v,e in states.items() if W>>v&1]
                if not origins:continue
                a=V.id()
                clauses.extend([-e,-K[W][0],a] for e in origins)
                rem=C&D[r]&~W
                esc=[A for A in types if A>>r&1 and pair(A,W)&1 and
                     all(A&C&~D[p] for p in bits(C&W))]
                for Y in types:
                    if rem&~Y:continue
                    clauses.append([-a,-K[Y][0]]+
                                   [K[A][int(A==Y or A==W)] for A in esc if pair(A,Y)&1])
    for i in range(s):
        atmost([x for K in byside for A,k in K.items() if A>>i&1 for x in k],
               7-H[i].bit_count())
    with Solver(name="cadical195",bootstrap_with=clauses) as sol:
        start=time.monotonic()
        while time.monotonic()-start<seconds:
            sol.conf_budget(3000)
            res=sol.solve_limited()
            if res is not None:
                if not res:return "UNSAT",None
                pos={v for v in sol.get_model() if v>0}
                return "SAT",[[hex(A) for A,k in K.items() for x in k if x in pos] for K in byside]
    return "UNKNOWN",None

with TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp);(p/"pair.cpp").write_text(native)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(p/"pair.cpp"),"-o",str(p/"pair.so")],check=True)
    lib=ct.CDLL(str(p/"pair.so"))
    templates=[]
    for G in nx.graph_atlas_g():
        if len(G)!=7 or nx.is_isomorphic(G,nx.path_graph(7)):continue
        H=tuple(sum(1<<j for j in G[i]) for i in range(7))
        def induced_p6():
            for S in combinations(range(7),6):
                J=G.subgraph(S)
                if sorted(dict(J.degree()).values())==[1,1,2,2,2,2] and nx.is_connected(J):
                    return True
            return False
        if induced_p6():continue
        components=[sum(1<<i for i in c) for c in nx.connected_components(G)]
        cs=[c for c in components if hard(H,c)]
        if cs:templates.append((nx.to_graph6_bytes(G,header=False).strip().decode(),H,cs[0],components))
    assert len(templates)==485
    templates.sort(key=lambda t:(t[2].bit_count(),sum(m.bit_count() for m in t[1]),t[0]))
    start=time.monotonic();counts=Counter();sat=[];unknown=[]
    for i,(tag,H,C,components) in enumerate(templates):
        if time.monotonic()-start>267:break
        state,wit=joint(lib,H,C,components,1.5)
        counts[C.bit_count(),state]+=1
        if state=="SAT":
            sat.append(tag)
            if len(sat)<=5:print("Relaxed joint witness:",tag,wit,flush=True)
        if state=="UNKNOWN":unknown.append(tag)
        if (i+1)%50==0:print("Progress",i+1,dict(counts),flush=True)
    print("Joint cap-7 screen: templates processed / 485:",sum(counts.values()),"outcomes:",dict(counts))
    print("Processed SAT templates:",sat,"UNKNOWN:",unknown,flush=True)
```

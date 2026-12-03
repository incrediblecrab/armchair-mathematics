```python
from collections import Counter
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess, time
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using M=unsigned;using G=array<M,24>;
M b(int i){return 1u<<i;}
int pc(M a){return __builtin_popcount(a);}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1) for(int i=__builtin_ctz(_##i),o##i=1;o##i;o##i=0)
bool path(const G&lo,const G&hi,int v,M av,int k){
    M a=lo[v]&av;if(k==1)return a;
    EACH(w,a)if(path(lo,hi,w,av&~(hi[v]|b(w)),k-1))return true;
    return false;
}
bool p6(const G&lo,const G&hi,int n){
    for(int i=0;i<n;i++)if(path(lo,hi,i,(b(n)-1)^b(i),5))return true;
    return false;
}
void edge(G&H,int i,int j){H[i]|=b(j);H[j]|=b(i);}
G add(G H,int z,M A){EACH(i,A)H[i]|=b(z);H[z]=A;return H;}
int game(const G&lo,const G&hi,int z,int r){
    M U=b(r)-1,D[24],Q[24],S[24][24],E[24][24],F[24][24],T[24][24];
    for(int i=0;i<z;i++){D[i]=lo[i]|b(i);Q[i]=hi[i]|b(i);}
    for(int i=0;i<z;i++)for(int j=0;j<z;j++)
        if(!(E[i][j]=S[i][j]=U&~(D[i]|D[j])))return 1;
    for(int t=2;;t++){
        for(int i=0;i<z;i++)for(int j=i;j<z;j++){
            M a=0;EACH(v,E[i][j])a|=Q[v];F[i][j]=F[j][i]=a&U;
        }
        for(int i=0;i<z;i++)for(int j=0;j<z;j++){
            M a=U;EACH(v,D[i])a&=F[v][j];T[i][j]=a;
        }
        bool ch=false;
        for(int i=0;i<z;i++)for(int j=i;j<z;j++){
            M a=S[i][j];EACH(v,D[j])a&=T[i][v];
            if(!a)return t;
            ch|=a!=E[i][j];E[i][j]=E[j][i]=a;
        }
        if(!ch)return 0;
    }
}
G base;int same[128][128];long long stats[10];
extern "C" void init(const M*rows,unsigned char*single,unsigned char*tab){
    base={};copy(rows,rows+7,base.begin());fill(stats,stats+10,0);
    for(M a=0;a<128;a++){
        G J=add(base,9,a|b(7));single[a]=!p6(J,J,10);
    }
    for(M a=0;a<128;a++)if(single[a])for(M c=a;c<128;c++)if(single[c])
        for(int q=0;q<2;q++){
            G J=add(base,9,a|b(7));int f=0;
            for(int e=0;e<2;e++){
                G K=add(J,10,c|b(7+q)|(e?b(9):0));
                if(!p6(K,K,11))f|=1<<e;
            }
            tab[q*16384+128*a+c]=tab[q*16384+128*c+a]=f;
            if(!q)same[a][c]=same[c][a]=(pc(a)>4||pc(c)>4)?f&1:f;
        }
}
void finish(G lo,G hi,const G&R){
    stats[6]++;
    for(int i=0;i<22;i++){
        int d=pc(lo[i]);if(d>7)return;
        if(d==7){EACH(j,hi[i]&~lo[i])hi[j]&=~b(i);hi[i]=lo[i];}
    }
    for(int i=0;i<22;i++)for(int j=0;j<22;j++)
        if(i!=j&&!(hi[i]&~(lo[j]|b(j))))return;
    if(p6(lo,hi,22)||game(lo,hi,22,14))return;
    // The following branch is only a pending unrestricted game, not a counterexample.
    for(int i=14;i<21;i++)EACH(j,hi[i]&~lo[i]){
        G K=hi;K[i]^=b(j);K[j]^=b(i);finish(lo,K,R);edge(lo,i,j);finish(lo,hi,R);return;
    }
    if(++stats[7]<=3){
        printf("FULL GRAPH REQUIRING UNRESTRICTED CHECK (hex rows):");
        for(int i=0;i<22;i++)printf(" %x",lo[i]);puts("");fflush(stdout);
    }
}
void pools(const G&R,const vector<M>&good,int a,int k,G lo,G hi,vector<M>&L){
    if(k==7){
        stats[5]++;
        finish(add(lo,21,127<<14),add(hi,21,127<<14),R);return;
    }
    for(int z=a;z<(int)good.size();z++){
        M A=good[z];bool ok=true;EACH(i,A)if(pc(lo[i])>=7){ok=false;break;}
        if(!ok)continue;
        G I=add(lo,14+k,A),J=add(hi,14+k,A);
        for(int j=0;j<k&&ok;j++){
            G P=add(R,14,L[j]);int code=0;
            for(int e=0;e<2;e++){
                G Q=add(add(P,15,A|(e?b(14):0)),16,b(14)|b(15));
                if(!p6(Q,Q,17))code|=1<<e;
            }
            if(!code)ok=false;
            if(code==2)edge(I,14+j,14+k);
            if(code&2)edge(J,14+j,14+k);
        }
        for(int i=14;i<=14+k&&ok;i++)if(pc(I[i])>=7)ok=false;
        if(ok){L.push_back(A);pools(R,good,z,k+1,I,J,L);L.pop_back();}
    }
}
void outer(const G&R){
    stats[2]++;
    M av=0;for(int i=0;i<14;i++)if(pc(R[i])<7)av|=b(i);
    vector<M> good;
    for(M A=av;A;A=(A-1)&av){
        if(pc(A)>6)continue;
        G J=add(add(R,14,A),15,b(14));
        if(p6(J,J,16))continue;
        if(!game(J,J,16,14))good.push_back(A);
    }
    if(good.empty())return;
    stats[3]++;stats[4]+=good.size();
    vector<M> L;pools(R,good,0,0,R,R,L);
}
void complete(G lo,G hi){
    stats[1]++;
    for(int i=8;i<14;i++){
        int d=pc(lo[i]);if(d>6)return;
        if(d==6){EACH(j,hi[i]&~lo[i])hi[j]&=~b(i);hi[i]=lo[i];}
    }
    if(p6(lo,hi,14)||game(lo,hi,14,14))return;
    int x=-1,y=-1,best=-1;
    for(int i=8;i<14;i++)EACH(j,hi[i]&~lo[i]){
        int score=pc(lo[i])+pc(lo[j]);if(score>best){best=score;x=i;y=j;}
    }
    if(x<0){outer(lo);return;}
    G K=hi;K[x]^=b(y);K[y]^=b(x);complete(lo,K);edge(lo,x,y);complete(lo,hi);
}
extern "C" void test(const M*L){
    stats[0]++;G lo=base,hi=base;
    for(int j=0;j<6;j++){
        lo=add(lo,8+j,L[j]|b(7));hi=add(hi,8+j,L[j]|b(7));
        for(int i=0;i<j;i++){
            int c=same[L[i]][L[j]];if(!c)return;
            if(c==2)edge(lo,8+i,8+j);if(c&2)edge(hi,8+i,8+j);
        }
    }
    complete(lo,hi);
}
extern "C" void totals(long long*a){copy(stats,stats+8,a);}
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

def run(lib,tag,deadline):
    G=nx.from_graph6_bytes(tag.encode())
    H=tuple(sum(1<<j for j in G[i]) for i in G)
    comps=[sum(1<<i for i in c) for c in nx.connected_components(G)]
    C,=[c for c in comps if hard(H,c)]
    def image(a,p):return sum(1<<p[i] for i in bits(a))
    aut=[[image(a,p) for a in range(128)] for p in permutations(range(7))
         if all(image(H[i],p)==H[p[i]] for i in range(7))]
    single=(ct.c_ubyte*128)();tab=(ct.c_ubyte*32768)()
    lib.init((ct.c_uint*7)(*H),single,tab)
    V=IDPool();clauses=[];K={}
    D=[a|1<<i for i,a in enumerate(H)]
    cap=[7-a.bit_count() for a in H]
    for q in (0,1):
        for A in range(128):
            if single[A] and A.bit_count()<6+q:
                m=min([6+q]+[cap[i]-(q==0) for i in bits(A)])
                if m>0:K[q,A]=[V.id() for _ in range(m)]
    types=list(K);sides=[[t for t in types if t[0]==q] for q in (0,1)]
    def atmost(xs,k):
        if k<0:clauses.append([])
        elif k<len(xs):clauses.extend(CardEnc.atmost(xs,k,vpool=V,encoding=EncType.seqcounter).clauses)
    for ks in K.values():clauses.extend([-b,a] for a,b in zip(ks,ks[1:]))
    for q,side in enumerate(sides):
        xs=[x for t in side for x in K[t]]
        atmost(xs,6+q)
        clauses.extend(CardEnc.atleast(xs,6,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in range(7):
        atmost([x for t in types if t[1]>>i&1 for x in K[t]],cap[i])
        atmost([x for t in sides[0] if t[1]>>i&1 for x in K[t]],cap[i]-1)
    for c in comps:clauses.append([K[t][0] for t in sides[0] if t[1]&c])
    flags={}
    for i,t in enumerate(types):
        q,A=t
        for u in types[i:]:
            p,B=u
            f=tab[(q!=p)*16384+128*A+B]
            if max(A.bit_count(),B.bit_count())+2>(6 if q==p==0 else 7):f&=1
            flags[t,u]=flags[u,t]=f
            if not f:
                if t!=u:clauses.append([-K[t][0],-K[u][0]])
                elif len(K[t])>=2:clauses.append([-K[t][1]])
    E={(v,r):V.id() for v in bits(C) for r in bits(C&~D[v])}
    for v in bits(C):clauses.append([e for (w,r),e in E.items() if w==v])
    for (v,r),e in E.items():
        safe=C&~D[v];Q=1<<r
        while True:
            z=Q
            for i in bits(Q):z|=H[i]&safe
            if z==Q:break
            Q=z
        if not hard(H,Q):
            for side in sides:clauses.append([-e]+[K[t][0] for t in side if t[1]&Q and not(t[1]>>v&1)])
        for w in bits(C&D[v]):
            clauses.append([-e]+[E[w,z] for z in bits(C&D[r]&~D[w])])
        for W in types:
            if W[1]>>v&1 and not(C&D[r]&~W[1]):clauses.append([-e,-K[W][0]])
    for r in bits(C):
        starts={v:e for (v,z),e in E.items() if z==r}
        for w in list(bits(C))+types:
            mobiletype=isinstance(w,tuple)
            foot=w[1] if mobiletype else D[w]
            origins=[e for v,e in starts.items() if foot>>v&1]
            if not origins:continue
            a=V.id()
            clauses.extend([-e,*([-K[w][0]] if mobiletype else []),a] for e in origins)
            rem=C&D[r]&~foot
            for side in sides:
                esc=[t for t in side if t[1]>>r&1
                     and (flags[t,w]&1 if mobiletype else not(t[1]>>w&1))
                     and all(t[1]&C&~D[p] for p in bits(C&foot))]
                for Y in side:
                    if rem&~Y[1]:continue
                    exits=[]
                    for t in esc:
                        j=int(t==Y or t==w)
                        if flags[t,Y]&1 and len(K[t])>j:exits.append(K[t][j])
                    clauses.append([-a,-K[Y][0],*exits])
    # Enforce degree capacity on each present footprint eagerly but
    # conditionally. If t itself is counted as a forced neighbor, subtract
    # that one copy, not the whole type.
    for t in types:
        for internal in ([True,False] if not t[0] else [False]):
            lits=[x for u in types if (not internal or u[0]==0) and flags[t,u]==2 for x in K[u]]
            bound=(6 if internal else 7)-1-t[1].bit_count()+int(flags[t,t]==2)
            if bound<len(lits):
                cc=CardEnc.atmost(lits,bound,vpool=V,encoding=EncType.seqcounter)
                clauses.extend([-K[t][0],*cl] for cl in cc.clauses)
    status="PARTIAL";models=0;nlabeled=0
    with Solver(name="cadical195",bootstrap_with=clauses) as sol:
        while time.monotonic()<deadline:
            sol.conf_budget(3000);res=sol.solve_limited()
            if res is None:continue
            if not res:
                status="EXHAUSTED";break
            model={v for v in sol.get_model() if v>0}
            L=tuple(A for q,A in sides[0] for x in K[q,A] if x in model)
            assert len(L)==6
            lib.test((ct.c_uint*6)(*L))
            orbit={tuple(sorted(f[A] for A in L)) for f in aut}
            for Q in orbit:sol.add_clause([-K[0,A][k-1] for A,k in Counter(Q).items()])
            models+=1;nlabeled+=len(orbit)
    st=(ct.c_longlong*8)();lib.totals(st)
    print(tag,status,"T multisets orbits/labeled:",models,nlabeled,
          "T_layouts,R_nodes,hard_R_leaves,hard_R_with_live_type,live_single_types,"
          "outer_layouts,full_nodes,pending_full_graphs:",list(st),flush=True)

with TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp);(p/"finish.cpp").write_text(src)
    subprocess.run(["g++","-O3","-shared","-fPIC","-std=c++17",str(p/"finish.cpp"),"-o",str(p/"finish.so")],check=True)
    lib=ct.CDLL(str(p/"finish.so"))
    end=time.monotonic()+272
    for name,budget in [("FhEG?",57),("FhEIG",57),("FhEMG",57),("FgAlO",260)]:
        run(lib,name,min(end,time.monotonic()+budget))
```

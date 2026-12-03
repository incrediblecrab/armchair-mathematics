```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from ctypes import CDLL, POINTER, c_int
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Remove dependence on the reported fold and component bounds if possible.
# For ANY component C of G-N[g] resisting the fixed guard, select an entrance
# x meeting C. Its single-entrance board must resist the two mobile cops.
# Pad C to 13 by adding false twins of a vertex outside N(x) in C. Such a
# vertex exists or x dominates C. Projecting each copy to its original
# preserves a cop win on the smaller board; false twins cannot both occur
# on an induced P6. Also Delta(C)<=|C|-5, or a guard leaves at most three
# vertices. Thus the padded residual has maximum degree <=8 and x still
# sees at most eight vertices. It belongs to the 13 attachable classes.
# Recover the possible smaller C by deleting only copies from a twin class.
catalog = [
(682,6533,7690,1301,6568,7697,8064,1107,602,357,236,118,118),
(690,7429,6794,1332,6537,7689,8064,1109,602,357,234,118,118),
(1322,4869,7178,2581,4904,7185,8064,8000,2259,1242,741,492,246),
(1330,6661,5386,2612,4873,7177,8064,8000,2261,1242,741,490,246),
(1450,4741,7434,2581,5032,7185,8064,2131,85,1114,613,236,118),
(1450,4869,7178,2709,4904,7185,8064,4169,2131,1114,613,364,246),
(1458,6661,5514,2612,5001,7177,8064,2133,2133,1114,613,490,118),
(2850,5637,6410,3604,4904,7185,8064,64,1109,91,362,109,118),
(2850,5637,6410,3604,4904,7185,8064,1088,1109,91,490,109,118),
(2850,5637,6410,3604,4904,7185,8064,1344,1237,91,490,109,118),
(2850,5637,6410,3604,4904,7185,8064,7744,1109,219,490,237,246),
(2850,5637,6410,3604,4904,7185,8064,8000,1237,219,490,237,246),
(2978,5637,6538,3604,5032,7185,8064,85,1109,91,362,109,118),
]
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def add(A,m):
    return tuple(z|(((m>>i)&1)<<len(A)) for i,z in enumerate(A))+(m,)
def induced(A,vs):
    return tuple(sum(1<<j for j,v in enumerate(vs) if A[u]>>v&1) for u in vs)
def graph(A):
    G=nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j>i)
    return G
families=defaultdict(list)
for A in catalog:
    candidates={A}
    for t in set(A):
        twins=[i for i,z in enumerate(A) if z==t]
        for k in range(1,len(twins)):
            candidates.add(induced(A,[i for i in range(13) if i not in twins[:k]]))
    for C in sorted(candidates):
        G=graph(C)
        bucket=families[tuple(sorted(dict(G.degree()).values()))]
        if not any(nx.is_isomorphic(G,F) for _,F in bucket):
            bucket.append((C,G))
cases=sorted((len(C),C,G) for bucket in families.values() for C,G in bucket)
print("Candidate component isomorphism classes by order:",dict(Counter(n for n,_,_ in cases)),flush=True)

cpp=r'''
#include <algorithm>
int ix(int z){return __builtin_ctz(unsigned(z));}
bool path(const int* l,const int* h,int v,int U,int k){
    int q=l[v]&U;
    if(k==5)return q;
    for(;q;q&=q-1)if(path(l,h,ix(q),U&~h[v],k+1))return true;
    return false;
}
extern "C" int p6(const int* l,const int* h,int n){
    for(int i=0;i<n;i++)if(path(l,h,i,((1<<n)-1)^(1<<i),1))return 1;
    return 0;
}
extern "C" int wins(const int* a,int n,int R){
    int N[24],w[24][24],t[24][24],f[24][24];
    for(int i=0;i<n;i++)N[i]=a[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int z=(N[i]|N[j])&R;if(z==R)return 1;w[i][j]=w[j][i]=z;
    }
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int b=R^w[i][j];for(int z=b;z;z&=z-1)b|=a[ix(z)];
            t[i][j]=t[j][i]=R&~b;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=0;for(int z=N[i];z;z&=z-1)v|=t[ix(z)][j];f[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int v=w[i][j];for(int z=N[j];z;z&=z-1)v|=f[i][ix(z)];
            if(v==R)return 1;
            ch|=v!=w[i][j];w[i][j]=w[j][i]=v;
        }
        if(!ch)return 0;
    }
}
'''
with TemporaryDirectory() as td:
    src=Path(td)/"test.cpp"; lib=Path(td)/"test.so"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
    F=CDLL(str(lib));ptr=POINTER(c_int)
    F.p6.argtypes=[ptr,ptr,c_int];F.wins.argtypes=[ptr,c_int,c_int]
    def arr(A):return (c_int*len(A))(*A)
    def p6(A,H=None):return bool(F.p6(arr(A),arr(A if H is None else H),len(A)))
    def win(A,R):return bool(F.wins(arr(A),len(A),R))
    totals=Counter()
    for no,(n,C,G) in enumerate(cases):
        R=(1<<n)-1
        if win(C,R):continue
        base=add(C,0)
        T=[]
        for m in range(1<<n):
            if m.bit_count()>8:continue
            A=add(base,m|1<<n)
            if not p6(A) and not win(A,R):T.append(m)
        if not any(T):continue
        assert T[0]==0
        P={}
        for i,j in combinations_with_replacement(range(len(T)),2):
            A=add(base,T[i]|1<<n)
            o=0
            for b in (0,1):
                Z=add(A,T[j]|1<<n|b<<(n+1))
                if not p6(Z) and not win(Z,R):o|=1<<b
            P[i,j]=P[j,i]=o
        acts={tuple(T.index(sum(1<<p[i] for i in bits(m))) for m in T)
              for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
        stats=Counter()
        examples=[]
        def visit(M,start,L,H):
            if len(M)==9:
                if not any(M):return
                stats["degree_pair_feasible"]+=1
                if any(tuple(sorted(a[t] for t in M))<M for a in acts):return
                stats["orbits"]+=1
                if p6(L,H):stats["permanent_path"]+=1;return
                if win(L,R):stats["guard_win"]+=1;return
                stats["undecided"]+=1
                if len(examples)<2:examples.append(tuple(T[t] for t in M))
                return
            for i in range(start,len(T)):
                m=T[i]
                if any(L[j].bit_count()>=9 for j in bits(m)):continue
                op=tuple(P[i,j] for j in M)
                if 0 in op:continue
                low=m|1<<n
                high=low
                for j,o in enumerate(op,n+1):
                    if o==2:low|=1<<j
                    if o&2:high|=1<<j
                if low.bit_count()>9 or any(L[j].bit_count()>=9 for j in bits(low)):continue
                visit(M+(i,),i,add(L,low),add(H,high))
        visit((),0,base,base)
        totals.update(stats)
        print("case",no,"order",n,"component",C,"nonempty types",len(T)-1,
              "empty/nonempty pair flags",sorted({P[0,j] for j in range(1,len(T))}),
              "counts",dict(stats),"unresolved examples",examples,flush=True)
    print("All component and empty-entrance cases:",dict(totals))
```

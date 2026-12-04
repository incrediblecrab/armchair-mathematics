```python
import itertools, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np

def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)

G=nx.Graph()
for i in range(7):
    G.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
def theta(S):
    g=G.subgraph(S)
    ends=sorted(v for v,d in g.degree() if d==3)
    if len(ends)!=2 or not all(g.degree(v) in (2,3) for v in S):return
    paths=sorted(nx.all_simple_paths(g,*ends),key=lambda p:(len(p),p))
    if [len(p) for p in paths]==[3,4,4] and set.union(*(set(p) for p in paths))==set(S):
        return ends,[p[1:-1] for p in paths]
for S in itertools.combinations(range(14),7):
    A=theta(S);B=theta(set(G)-set(S))
    if A and B:break
assert A and B
aa=sum(A[1],[]);bb=sum(B[1],[])
perm=[next(i for i,v in enumerate(aa) if G.has_edge(v,u)) for u in bb]
print("theta halves (endpoints, three path interiors)",A,B,"cut transport",perm,flush=True)
D=list(itertools.permutations(range(4),2));di={d:i for i,d in enumerate(D)}
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
def wcanon(w):
    t=canon(tuple(c for j in w for c in D[j]))
    return tuple(di[t[i:i+2]] for i in range(0,10,2))
words=sorted({wcanon(w) for w in itertools.product(range(12),repeat=5)})
wid={w:i for i,w in enumerate(words)}
swap=np.array([wid[wcanon(tuple(di[D[w[j]][::-1]] for j in perm))] for w in words],np.int32)
print("four-colour ordered cut partitions",len(words),flush=True)

src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using Mat=array<U,12>;using V=vector<int>;
int M,W,R[12],o[7],DID[12][12][12];vector<array<int,5>>words;
vector<array<int,3>> X[8];U Y[8][12][12];Mat tab[12][8];
Mat times_(const Mat&a,const Mat&b){Mat r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
bool match(int ox,int oy,const Mat&a,const Mat&b,const Mat&c){
 for(auto [i,j,k]:X[ox]){
 int p=a[i],q=b[j],z=c[k];if(!p||!q||!z)continue;
 while(p){auto&row=Y[oy][__builtin_ctz(p)];p&=p-1;int h=q;while(h){if(row[__builtin_ctz(h)]&z)return true;h&=h-1;}}
 }return false;}
void init(){ifstream f("tables");f>>M;for(auto&r:R)f>>r;
 for(int h=0;h<M;h++){for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t){X[h].push_back({i,j,k});Y[h][R[i]][R[j]]|=1<<R[k];tab[k][h][R[i]]|=1<<j;}}}
 ifstream wf("words");array<int,5>a;while(wf>>a[0]){for(int j=1;j<5;j++)wf>>a[j];words.push_back(a);}W=words.size();}
int main(int argc,char**argv){init();ifstream cfg("configs");ofstream res("result",ios::binary);int count=0;array<int,7>v;
 while(cfg>>v[0]){for(int i=1;i<7;i++)cfg>>v[i];Mat b[12][12],c[12][12];for(int i=0;i<12;i++)for(int j=0;j<12;j++){b[i][j]=times_(tab[i][v[3]],tab[j][v[4]]);c[i][j]=times_(tab[i][v[5]],tab[j][v[6]]);}
 vector<unsigned char>buf((W+7)/8);for(int h=0;h<W;h++){auto w=words[h];if(match(v[0],v[1],tab[w[0]][v[2]],b[w[1]][w[2]],c[w[3]][w[4]]))buf[h/8]|=1<<(h%8);}
 res.write((char*)buf.data(),buf.size());count++;}
 cout<<"complete half projections "<<count<<endl;}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","s.cpp","-o","run"],cwd=p,check=True)
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(len(opts),file=f);print(*(di[d[::-1]] for d in D),file=f)
        for m in opts:
            print(*(int(bool(m&(1<<ids[canon(e1+e2+e3)]))) for e1,e2,e3 in itertools.product(D,repeat=3)),file=f)
    # First exhaust arbitrary bare/triangle patterns in both halves. Include
    # every single sufficient-core substitution as well, and nonuniform
    # mixtures with an endpoint or path restricted to these additional cores.
    configs=set(itertools.product(range(2),repeat=7))
    for j in range(7):
        for h in range(2,8):
            for base in [(0,)*7,(1,)*7]:
                v=list(base);v[j]=h;configs.add(tuple(v))
    for a,b in itertools.product(range(8),repeat=2):
        configs.add((a,b,0,0,0,0,0))
        configs.add((0,0,0,a,b,0,0))
        configs.add((0,0,a,b,0,0,0))
    configs=sorted(configs)
    (p/"configs").write_text("\n".join(" ".join(map(str,v)) for v in configs))
    subprocess.run(["./run"],cwd=p,check=True,timeout=195)
    raw=np.fromfile(p/"result",np.uint8).reshape(len(configs),-1)
    mat=np.unpackbits(raw,axis=1,bitorder="little")[:,:len(words)].astype(bool)
    right=mat[:,swap]
    def big(row):
        return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
    am=list(map(big,mat));bm=list(map(big,right))
    triidx=[i for i,v in enumerate(configs) if max(v)<=1]
    zero=configs.index((0,)*7)
    for name,I in [("bare/triangle",triidx),("all enumerated half choices",list(range(len(configs))))]:
        commonA=np.logical_and.reduce(mat[I]);commonB=np.logical_and.reduce(right[I])
        ciA=big(commonA);ciB=big(commonB)
        counts=[(am[i]&bm[j]).bit_count() for i in I for j in I if (i,j)!=(zero,zero)]
        print(name,"half choices",len(I),"closed choices",len(I)**2,
              "individual boundary sizes",min(am[i].bit_count() for i in I),max(am[i].bit_count() for i in I),
              "common boundary",commonA.sum(),commonB.sum(),
              "nontrivial pairs failing",counts.count(0),"minimum positive overlap",min(c for c in counts if c),
              "bare/bare match",(am[zero]&bm[zero]).bit_count(),flush=True)
        for label,L,core in [("A",am,ciB),("B",bm,ciA)]:
            failures=[configs[i] for i in I if not L[i]&core]
            print(label,"patterns missing opposite universal core",len(failures),"first",failures[:3])
        # Count antichain-minimal relations restricted to words feasible
        # on the opposite all-bare half. Report cut words with high reuse.
        inc=sorted({am[i] for i in I},key=int.bit_count);minimal=[]
        for m in inc:
            if not any((k&m)==k for k in minimal):minimal.append(m)
        print("inclusion-minimal full half projections",len(minimal),
              "largest #patterns sharing a cut word",int(mat[I].sum(axis=0).max()))
```

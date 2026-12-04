```python
from pathlib import Path
import sys, time
work = Path("/tmp/two_seams_lmr2ycyw")
sys.path.insert(0,str(work))
src = r'''
from join import *
import numpy as np
from itertools import product
from functools import reduce
from operator import or_
from collections import defaultdict
from pathlib import Path
HERE=Path(__file__).parent
tri=list(combinations(range(14),3))
idx={f:i for i,f in enumerate(tri)}
def fi(*f): return idx[tuple(sorted(f))]
@lru_cache(None)
def triang(g):
    if len(g)<3: return ((),)
    return tuple((fi(g[0],g[k],g[-1]),)+a+b
                 for k in range(1,len(g)-1)
                 for a in triang(g[:k+1]) for b in triang(g[k:]))
def catalog():
    path=HERE/'faces.npy'
    if path.exists(): return np.load(path)
    F=np.empty((sum(x[1][-1] for x in groups.values()),13),np.uint16)
    n=0
    for ss,cum in groups.values():
        for S in ss:
            gs=list(map(tuple,gaps(S)))
            hub=tuple(fi(13,g[0],g[-1]) for g in gs)
            for t in product(*(triang(g) for g in gs)):
                F[n]=hub+sum(t,()); n+=1
    assert n==len(F)
    np.save(path,F)
    return F
F=catalog()
def bits(x): return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def union(seq): return reduce(or_,seq,0)
U=(1<<len(F))-1
def facebits():
    present=np.zeros((len(tri),len(F)),bool)
    present[F,np.arange(len(F))[:,None]]=True
    return [bits(row) for row in present]
FB=facebits()
EB=[[0]*14 for _ in range(14)]
for f,bits0 in zip(tri,FB):
    if bits0:
        for i,j in combinations(f,2):
            EB[i][j]|=bits0; EB[j][i]|=bits0
def half(i): return tuple(tri[k] for k in F[i])
wheel=len(F)-1
K=[e for e in combinations(range(10),2) if e not in seams and EB[e[0]][e[1]]]
markedcounts=[np.sum(np.array([eligible(f,s) for f in tri])[F],axis=1) for s in (0,1)]
weights=[{m:bits(x==m) for m in set(map(int,x))} for x in markedcounts]
def census():
    # Aggregate equal sets of nonseam chords, with multiplicity and mark weights.
    chord=np.zeros(len(F),dtype=np.uint64)
    for k,(i,j) in enumerate(K):
        bv=EB[i][j].to_bytes((len(F)+7)//8,'little')
        has=np.unpackbits(np.frombuffer(bv,np.uint8),bitorder='little')[:len(F)]
        chord|=has.astype(np.uint64)<<k
    count=defaultdict(int); weight=defaultdict(int)
    for key,m in zip(chord.tolist(),markedcounts[0].tolist()):
        count[key]+=1; weight[key]+=1<<m
    plain=marked=0
    for key,n in count.items():
        bad=0; s=key
        while s:
            k=(s&-s).bit_length()-1
            i,j=K[k]; bad|=EB[i][j]; s&=s-1
        good=U^bad
        plain+=n*good.bit_count()
        marked+=weight[key]*sum((good&b).bit_count()<<m for m,b in weights[1].items())
    return len(count),plain,marked
Ewheel=edges(half(wheel))
def localmap(side):
    return tuple(v if side==0 or v<10 else v+4 for v in range(14))
def wheelcoverage(col,varside):
    # Return exactly the variable halves for which this particular core coloring
    # already works without tips AND every permitted face is rainbow.
    V=localmap(varside); W=localmap(1-varside)
    extra=[set() for _ in range(19)]
    for a,b in Ewheel:
        x,y=W[a],W[b]; extra[x].add(y); extra[y].add(x)
    for v in ring:
        extra[v].add(18); extra[18].add(v)
    assert all(len({col[u] for u in extra[v]})>=min(3,len(extra[v]))
               for v in (*W[10:],18))
    assert all(len({col[W[j]] for j in f})==3 for f in half(wheel) if eligible(f,1-varside))
    ans=U^union(t for t,f in zip(FB,tri) if t and eligible(f,varside) and len({col[V[j]] for j in f})<3)
    for v in range(14):
        extra_colors={col[u] for u in extra[V[v]]}
        sees=[U if c in extra_colors else union(EB[v][j] for j in range(14) if col[V[j]]==c)
              for c in C]
        a,b,c,d=sees
        at3=((a&b)&(c|d))|((c&d)&(a|b))
        if v in (11,12):
            fixed=(5,12) if v==11 else (11,0)
            deg2=U^union(EB[v][j] for j in range(14) if j not in fixed)
            if col[V[fixed[0]]]!=col[V[fixed[1]]]: at3|=deg2
        ans&=at3
    return ans
def weight(bits0,side):
    return sum((bits0&b).bit_count()<<m for m,b in weights[side].items())
'''
(work/"catalogue.py").write_text(src)
from catalogue import *
print("half count",len(F),"eligible mark-count histograms",
      [{m:b.bit_count() for m,b in sorted(w.items())} for w in weights],flush=True)
print("distinct chord sets, admissible ordered core pairs, admissible ordered marked pairs",census(),flush=True)
import pickle
def save(side,state):
    with open(work/f'wheel{side}.pkl','wb') as f: pickle.dump(state,f)
for varside in (0,1):
    start=time.monotonic()
    todo=U; fail=0; nw=0; W=half(wheel)
    while todo and time.monotonic()-start<88:
        bit=todo&-todo
        i=bit.bit_length()-1
        a,d=(half(i),W) if not varside else (W,half(i))
        fs,N,M=prepare(a,d)
        w=solve(N,M,strong=True)
        if w is None:
            fail|=bit; todo^=bit; continue
        cover=wheelcoverage(w,varside)
        assert cover&bit
        todo &= ~cover
        nw+=1
    save(varside,(todo,fail,nw))
    passed=U^(todo|fail)
    print("variable side", "AB"[varside],"certified all masks on core pairs",passed.bit_count(),
          "certified marked pairs",weight(passed,varside)*(1<<int(markedcounts[1-varside][wheel])),
          "core witnesses",nw,"strong-UNSAT (not candidates)",fail.bit_count(),
          "not yet classified",todo.bit_count(),flush=True)
```

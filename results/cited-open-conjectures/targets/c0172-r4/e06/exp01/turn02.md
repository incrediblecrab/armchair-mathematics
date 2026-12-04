```python
import pathlib, sys, pickle
work = pathlib.Path("/tmp/quadjoin_v6yriswc")
sys.path.insert(0,str(work))
from quad import *

searchsrc = r'''
from quad import *
from collections import Counter
import pickle
from pathlib import Path
work=Path(__file__).parent
def read(name):
    with (work/name).open("rb") as f: return pickle.load(f)
def save(name,data):
    with (work/(name+".tmp")).open("wb") as f: pickle.dump(data,f)
    (work/(name+".tmp")).replace(work/name)
@cache
def orientations(P):
    return tuple(sorted({rotate(P,k):k for k in range(8)}.items()))
def rank(P):
    return (P[2].bit_count(),len(acc(P)),P)
def basis(profiles):
    # Subset after a dihedral relabeling, with EXACTLY the same chords and thresholds.
    kept=[]; buckets=defaultdict(list)
    for P in sorted(profiles,key=rank):
        h,d,X=P
        if any(Y&X==Y for Y in buckets[h,d]): continue
        kept.append(P)
        for (k,e,Y),_ in orientations(P): buckets[k,e].append(Y)
    return kept
def rebuild(P,recipes):
    r=recipes[P]
    if len(r)==4:
        _,F,s,k=r
        return oriented(expand(F,s),k)
    A,ka,B,kb,k=r
    return oriented(joined_faces(oriented(rebuild(A,recipes),ka),
                                 oriented(rebuild(B,recipes),kb)),k)
def run_basis(recipes,inputs,label):
    B=basis(inputs); used=set(); rnd=0
    print(label,"initial profiles, minimal",len(inputs),len(B),flush=True)
    while True:
        rnd+=1; t=monotonic(); generated=set()
        legal=reject=0
        for u,P in enumerate(B):
            for Q in B[:u+1]:
                pair=(min(P,Q),max(P,Q))
                if pair in used: continue
                used.add(pair)
                for A,ka in orientations(P):
                    for C,kb in orientations(Q):
                        J=join(A,C)
                        if J is None: reject+=1; continue
                        legal+=1
                        K,k=canon(J)
                        if K not in recipes: recipes[K]=(P,ka,Q,kb,k)
                        if not acc(K):
                            F=rebuild(K,recipes)
                            print("CANDIDATE bounded triangles",F,flush=True)
                            save("candidate.pkl",F)
                            raise RuntimeError("candidate: independently certify")
                        generated.add(K)
        N=basis(set(B)|generated)
        print(label,"round,operand pairs total,legal,reject,distinct output,basis,new minimal,sec",
              rnd,len(used),legal,reject,len(generated),len(N),len(set(N)-set(B)),
              round(monotonic()-t,2),flush=True)
        if set(N)==set(B): break
        B=N
    return B
'''
(work/"qsearch.py").write_text(searchsrc)
from qsearch import *
seeds,first=read("round1.pkl"); recipes={**seeds,**first}
B=run_basis(recipes,list(seeds),"seeds<=7")
save("basis7.pkl",(recipes,B))
print("minimal basis (chords, capped degrees, downward states, maximal states, accepting boundary patterns)")
print(Counter((h,d,X.bit_count(),len(maxima(X)),len(acc((h,d,X)))) for h,d,X in B))
print("profiles with stored constructions",len(recipes))
```

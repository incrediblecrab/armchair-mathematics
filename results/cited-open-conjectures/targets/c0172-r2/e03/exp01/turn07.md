```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Minisat22
import time, json

start=time.monotonic()
K4=((1,2,3),(0,3,2),(0,1,3),(0,2,1))
def canon(R,x=None):
    n=len(R); d=list(map(len,R))
    roots=[x] if x is not None else [u for u in range(n) if d[u]==min(d)]
    least=min(d[w] for u in roots for w in R[u]); best=None
    for u in roots:
        for v in R[u]:
            if d[v]!=least: continue
            for sign in (-1,1):
                ids={u:0}; q=[(u,v)]; out=[]
                for z,w in q:
                    row=R[z]; j=row.index(w); out.append(len(row))
                    for i in range(len(row)):
                        y=row[(j+i*sign)%len(row)]
                        if y not in ids: ids[y]=len(q); q.append((y,z))
                        out.append(ids[y])
                k=bytes(out)
                if best is None or k<best: best=k
    return best

def grow(S):
    out={}
    for R in S:
        w=len(R)
        for u,r in enumerate(R):
            for i,j in combinations(range(len(r)),2):
                a,b=r[i],r[j]; T=list(R)
                T[u]=(a,w,b)+r[j+1:]+r[:i]; T.append(r[i:j+1]+(u,))
                for z in r[i+1:j]: T[z]=tuple(w if y==u else y for y in R[z])
                q=R[a].index(u); T[a]=R[a][:q]+(w,)+R[a][q:]
                q=R[b].index(u)+1; T[b]=R[b][:q]+(w,)+R[b][q:]
                if min(len(T[u]),len(T[w]))!=min(map(len,T)): continue
                T=tuple(T); out.setdefault(canon(T),T)
    return list(out.values())

def disks(R):
    F=set()
    for u,row in enumerate(R):
        for j,v in enumerate(row):
            w=row[(j+1)%len(row)]
            assert R[v][(R[v].index(w)+1)%len(R[v])]==u
            F.add(tuple(sorted((u,v,w))))
    assert len(F)==2*len(R)-4
    seen=set()
    for x in range(len(R)):
        key=canon(R,x)
        if key in seen: continue
        seen.add(key); lab=lambda y:y-int(y>x)
        D=tuple(tuple(lab(w) for w in row if w!=x) for u,row in enumerate(R) if u!=x)
        o=tuple(map(lab,R[x]))
        f=tuple(sorted(tuple(map(lab,t)) for t in F if x not in t))
        pairs=[(u,o[i-1]) for i,u in enumerate(o) if len(D[u])==len(D[o[i-1]])==3]
        yield D,o,f,pairs

def diagnose(D,F,pairs):
    n=len(D);h=len(F); C=[[1]]; A=[]
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]; Q=[5*n+i+1 for i in range(h)]
    U=[h+v+1 for v in range(n)]; Z=[h+n+j+1 for j in range(len(pairs))]
    A.append(Z)
    for v,row in enumerate(D):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        for s in combinations(range(4),min(3,len(row))-1):
            C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in s])
        ii=[i+1 for i,t in enumerate(F) if v in t]
        A.append([U[v]]+ii); A.extend([-U[v],-j] for j in ii)
    for z,(u,v) in zip(Z,pairs): A.extend(([-z,U[u]],[-z,U[v]]))
    for j,t in enumerate(F):
        for v,w in combinations(t,2):
            C.extend([-Q[j],-X(v,k),-X(w,k)] for k in range(4))
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q)
        while mark.solve():
            mm=set(mark.get_model())
            M=tuple(j for j in range(h) if j+1 in mm)
            pp=[p for p,u in zip(P,U) if u in mm]; qq=[Q[j] for j in M]
            if not (col.solve(assumptions=pp+Q) or col.solve(assumptions=P+qq)):
                # Minimize cardinality on this disk, retaining the untouched pair.
                for k in range(len(M)+1):
                    for J in combinations(range(h),k):
                        touched={v for j in J for v in F[j]}
                        if all(touched.intersection(pair) for pair in pairs): continue
                        pp=[P[v] for v in range(n) if v not in touched]; qq=[Q[j] for j in J]
                        if not col.solve(assumptions=pp+Q) and not col.solve(assumptions=P+qq):
                            return J,col.solve(assumptions=pp+qq)
                raise AssertionError
            model=set(col.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(n)]
            block=[U[v] for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))]
            block += [j+1 for j,t in enumerate(F) if len({c[w] for w in t})<3]
            assert not set(block)&mm
            mark.add_clause(block)
    return None

def exact_counts(D,o,F,J,pairs):
    n=len(D); marked=[F[j] for j in J]
    touched={v for t in marked for v in t}
    anchor=marked[0]; free=[v for v in range(n) if v not in anchor]
    G=[list(row) for row in D]
    for g,t in enumerate(marked,n):
        G.append(list(t))
        for v in t: G[v].append(g)
    counts=Counter(); palette=Counter(); example=None
    for word in product(range(4),repeat=len(free)):
        c=[0]*n
        for v,k in zip(anchor,(0,1,2)): c[v]=k
        for v,k in zip(free,word): c[v]=k
        if any(len({c[w] for w in t})<3 for t in marked): continue
        B={v for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))}
        if B-touched: continue
        counts["extending_core"]+=1
        counts["base_valid"]+=not B
        counts["all_faces_rainbow"]+=all(len({c[w] for w in t})==3 for t in F)
        missing=[6-sum(c[w] for w in t) for t in marked]
        for guards in product(range(4),repeat=len(J)):
            full=c+list(guards)
            seen=[len({full[w] for w in row}) for row in G]
            if any(k<min(3,len(row)) for k,row in zip(seen,G)): continue
            counts["expanded"]+=1
            palette[sum(k==l for k,l in zip(guards,missing))]+=1
            if example is None and list(guards)==missing: example=(full,seen,sorted(B))
    assert example and counts["extending_core"] and not counts["base_valid"] and not counts["all_faces_rainbow"]
    print("MIXED EXAMPLE",json.dumps(dict(rotation=D,outer=o,bounded_faces=F,marked=marked,
          untouched_adjacent_pairs=[p for p in pairs if not touched.intersection(p)],
          normalized_by_fixing_first_marked_triangle_to_012=dict(counts),
          labeled_counts={k:24*v for k,v in counts.items()},
          normalized_expanded_by_number_of_missing_color_guards=sorted(palette.items()),
          example_colors=example[0],example_open_neighborhood_diversities=example[1],
          example_core_failing_vertices=example[2])),flush=True)

S=[K4]
for n,expected in enumerate((1,1,2,5,14,50,233,1249),3):
    assert len(S)==expected
    nd=eligible=0
    for R in S:
        for D,o,F,pairs in disks(R):
            nd+=1
            if not pairs: continue
            eligible+=1
            if time.monotonic()-start>250:
                print("TIME LIMIT core",n,"prefix",nd,"eligible",eligible,flush=True)
                raise SystemExit
            res=diagnose(D,F,pairs)
            if res is not None:
                J,exists=res
                if not exists:
                    print("CANDIDATE",json.dumps(dict(rotation=D,outer=o,marked=[F[i] for i in J])),flush=True)
                else:
                    print("FIRST MIXED CORE ORDER",n,"prefix disks",nd,"eligible",eligible,flush=True)
                    exact_counts(D,o,F,J,pairs)
                raise SystemExit
    print("EXHAUSTED core",n,"disks",nd,"eligible",eligible,"no mixed-only marking with untouched pair",flush=True)
    if n<10: S=grow(S)
```

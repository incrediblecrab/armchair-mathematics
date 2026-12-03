```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Minisat22
import json, time

# Diagnostic: can a marking defeat BOTH common shortcuts while leaving
# two adjacent degree-three boundary vertices completely untouched?
start = time.monotonic()
K4 = ((1,2,3),(0,3,2),(0,1,3),(0,2,1))
sphere_counts = {4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249}

def canon(R, root=None):
    n=len(R); d=list(map(len,R))
    roots=[root] if root is not None else [v for v in range(n) if d[v]==min(d)]
    md=min(d[w] for v in roots for w in R[v])
    best=None
    for v in roots:
        for w in R[v]:
            if d[w]!=md: continue
            for sign in (-1,1):
                ids={v:0}; q=[(v,w)]; word=[]
                for x,y in q:
                    row=R[x]; j=row.index(y); word.append(len(row))
                    for a in range(len(row)):
                        z=row[(j+a*sign)%len(row)]
                        if z not in ids: ids[z]=len(q); q.append((z,x))
                        word.append(ids[z])
                k=bytes(word)
                if best is None or k<best: best=k
    return best

def grow(S):
    out={}
    for R in S:
        w=len(R)
        for u,row in enumerate(R):
            for i,j in combinations(range(len(row)),2):
                a,b=row[i],row[j]; T=list(R)
                T[u]=(a,w,b)+row[j+1:]+row[:i]; T.append(row[i:j+1]+(u,))
                for z in row[i+1:j]: T[z]=tuple(w if y==u else y for y in R[z])
                t=R[a].index(u); T[a]=R[a][:t]+(w,)+R[a][t:]
                t=R[b].index(u)+1; T[b]=R[b][:t]+(w,)+R[b][t:]
                T=tuple(T); out.setdefault(canon(T),T)
    return list(out.values())

def disks(R):
    F=set()
    for u,row in enumerate(R):
        for i,v in enumerate(row):
            w=row[i-1]
            assert R[v][R[v].index(u)-1]==w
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

def diagnose(D,o,F,pairs):
    n=len(D);h=len(F)
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]
    Q=[5*n+i+1 for i in range(h)]
    U=[h+v+1 for v in range(n)]
    Z=[h+n+j+1 for j in range(len(pairs))]
    C=[[X(0,0)]]; A=[Z]
    for v,row in enumerate(D):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        for s in combinations(range(4),min(3,len(row))-1):
            C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in s])
        ii=[i+1 for i,t in enumerate(F) if v in t]
        A.append([U[v]]+ii); A.extend([-U[v],-j] for j in ii)
    for z,(u,v) in zip(Z,pairs):
        A.extend(([-z,U[u]],[-z,U[v]]))
    for j,t in enumerate(F):
        for v,w in combinations(t,2):
            C.extend([-Q[j],-X(v,k),-X(w,k)] for k in range(4))
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q)
        while mark.solve():
            mm=set(mark.get_model())
            M=tuple(j for j in range(h) if j+1 in mm)
            cp=[p for p,u in zip(P,U) if u in mm]; cq=[Q[j] for j in M]
            if not (col.solve(assumptions=cp+Q) or col.solve(assumptions=P+cq)):
                if not col.solve(assumptions=cp+cq):
                    print("CANDIDATE",json.dumps(dict(rotation=D,outer=o,marked=[F[i] for i in M])),flush=True)
                    raise SystemExit
                # Find the fewest marks giving this effect on this disk.
                for k in range(1,len(M)+1):
                    for J in combinations(range(h),k):
                        touched=set().union(*(set(F[j]) for j in J))
                        if all(touched.intersection(pair) for pair in pairs): continue
                        pp=[P[v] for v in range(n) if v not in touched]; qq=[Q[j] for j in J]
                        if not col.solve(assumptions=pp+Q) and not col.solve(assumptions=P+qq):
                            return J
                raise AssertionError
            model=set(col.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(n)]
            block=[U[v] for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))]
            block += [j+1 for j,t in enumerate(F) if len({c[w] for w in t})<3]
            assert not set(block)&mm
            mark.add_clause(block)
    return None

def exact_counts(D,o,F,M):
    n=len(D); marked=[F[j] for j in M]; touched=set().union(*map(set,marked))
    anchor=marked[0]; free=[v for v in range(n) if v not in anchor]
    expanded=[list(row) for row in D]
    for i,t in enumerate(marked,n):
        expanded.append(list(t))
        for v in t: expanded[v].append(i)
    def good(A,c):
        return all(len({c[w] for w in row})>=min(3,len(row)) for row in A)
    counts=Counter(); example=None; palettes=Counter()
    for word in product(range(4),repeat=len(free)):
        c=[0]*n
        for v,k in zip(anchor,(0,1,2)): c[v]=k
        for v,k in zip(free,word): c[v]=k
        if any(len({c[w] for w in t})<3 for t in marked): continue
        B={v for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))}
        if B-touched: continue
        counts["extending core"]+=1
        counts["core already passes"]+=not B
        counts["all core triangles rainbow"]+=all(len({c[w] for w in t})==3 for t in F)
        missing=[6-sum(c[w] for w in t) for t in marked]
        assert good(expanded,c+missing)
        if example is None: example=(c+missing,sorted(B))
        for guards in product(range(4),repeat=len(M)):
            colors=c+list(guards)
            if good(expanded,colors):
                counts["expanded"]+=1
                palettes[sum(x==y for x,y in zip(guards,missing))]+=1
    assert counts["extending core"] and not counts["core already passes"] and not counts["all core triangles rainbow"]
    print("MIXED EXAMPLE",json.dumps(dict(rotation=D,outer=o,faces=F,marked=marked,
          untouched_adjacent_degree_three=[(v,o[i-1]) for i,v in enumerate(o)
            if len(D[v])==len(D[o[i-1]])==3 and not {v,o[i-1]}&touched],
          normalized_counts=dict(counts),labeled_counts={k:24*val for k,val in counts.items()},
          normalized_expanded_by_number_of_missing_color_guards=sorted(palettes.items()),
          example_expanded_colors=example[0],example_base_failing_vertices=example[1])),flush=True)

S=[K4]
for n in range(3,11):
    assert len(S)==sphere_counts[n+1]
    nd=eligible=0
    for R in S:
        for D,o,F,pairs in disks(R):
            nd+=1
            if not pairs: continue
            eligible+=1
            if time.monotonic()-start>255:
                print("TIME LIMIT core",n,"disks",nd,"eligible",eligible,flush=True)
                raise SystemExit
            M=diagnose(D,o,F,pairs)
            if M is not None:
                print("FIRST MIXED CORE ORDER",n,"prefix disks",nd,"eligible",eligible,flush=True)
                exact_counts(D,o,F,M)
                raise SystemExit
    print("EXHAUSTED core",n,"disks",nd,"eligible",eligible,"no mixed-only marking with untouched pair",flush=True)
    if n<10: S=grow(S)
```

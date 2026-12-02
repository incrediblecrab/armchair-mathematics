```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Replace both marked-face regions of the unique missed-shared-word example,
# preserving the two untouched components and every one of their neighbors.
F = [(0,1,7),(0,7,6),(1,2,8),(1,8,7),(2,3,8),(3,9,8),(3,4,10),
     (3,10,9),(4,5,10),(5,11,10),(6,7,13),(6,13,12),(7,8,14),
     (7,14,13),(8,9,15),(8,15,14),(9,10,15),(10,16,15),
     (10,11,16),(11,17,16)]
P = (5,11,17,16,15,14,13,12,6)
B = (0,1,2,3,4,9)
A = tuple(range(18,28))
for i,(v,w) in enumerate(zip(P,P[1:])):
    z = 20+i
    F.extend(((v,w,z),(w,18,z),(18,v,z)))
F.append((18,5,19))
M0 = (9,10,11,12,13,15,17,18,19)
left0, right0 = (10,11,12,13,15), (9,17,18,19)
L, R = (15,14,13,12,6,7,8), (15,16,17,11,5,10)
bare = [f for i,f in enumerate(F) if i not in M0]
def edges(fs):
    return Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
def cycle(p):
    return {tuple(sorted((p[i-1],p[i]))) for i in range(len(p))}
for p,idx in ((L,left0),(R,right0)):
    assert {e for e,m in edges([F[i] for i in idx]).items() if m==1} == cycle(p)
assert set(L)&set(R)=={15}
N=[set() for _ in range(28)]
for u,v in edges(F): N[u].add(v); N[v].add(u)
bd=tuple(sorted(set.union(*(N[v] for v in B))-set(B)))
sh=tuple(sorted(set(bd)&set(P)))
assert set(L)|set(R)==set(range(28))-set(A)-set(B)
assert not set(A)&set.union(*(N[v] for v in B))
assert set(P)==set.union(*(N[v] for v in A))-set(A)
assert set(M0)=={i for i,f in enumerate(F) if not (set(A+B)&set(f))}
def canon(seq):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in seq)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def names(k):
    return [w for w in product(range(4),repeat=k) if w==canon(w)
            and all(w[i]!=w[i-1] for i in range(k))]
WL,WR=names(len(L)),names(len(R))
assert WL and WR

# For B use its actual open neighborhoods; the internal coloring need not
# respect any edge. For A its trisection vertices force and suffice for
# proper consecutive P-colors and a missing hub color.
def lit(v,c): return 4*v+c+1
def formula(n,vs,adj):
    clauses=[]
    for v in range(n):
        clauses.append([lit(v,c) for c in range(4)])
        clauses.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2))
    for v in vs:
        s=adj[v]
        if s:
            for bad in combinations(range(4),min(3,len(s))-1):
                clauses.append([lit(w,c) for w in s for c in range(4) if c not in bad])
    return clauses
bs=Solver(name='g3',bootstrap_with=formula(28,B,N))
@lru_cache(None)
def ext(word):
    return bs.solve(assumptions=[lit(v,c) for v,c in zip(bd,word)])
perms=[(0,)+s for s in permutations((1,2,3))]
shape=(len(WL),len(WR))
cells=np.zeros((*shape,4),dtype=np.int64)
shared_words=sorted({canon(w) for w in product(range(4),repeat=len(sh))})
sflag=np.zeros((*shape,len(shared_words)),dtype=np.uint8)
for i,l in enumerate(WL):
    for j,r in enumerate(WR):
        seen=set()
        for perm in perms:
            col=dict(zip(L,l))
            col.update((v,perm[c]) for v,c in zip(R,r))
            row=canon(col[v] for v in sorted(col))
            if row in seen: continue
            seen.add(row)
            pw=tuple(col[v] for v in P)
            x=len(set(pw))<=3 and all(c!=d for c,d in zip(pw,pw[1:]))
            y=ext(canon(col[v] for v in bd))
            cells[i,j,int(x)+2*int(y)]+=1
            q=shared_words.index(canon(col[v] for v in sh))
            sflag[i,j,q] |= int(x)+2*int(y)+4*int(x and y)
bs.delete()
win=cells[:,:,3]>0
print("LOBE_CYCLES",L,R,"shared_neighbors",sh,"B_external",bd,
      "cycle_word_counts",shape,"winning_word_pairs",int(win.sum()),"of",win.size)

# All polygon dissections where each cell is either a triangle or coned
# from one private interior vertex. Distinct equality-pattern relations
# suffice both for actual replacements and for hypothetical exterior caps.
@lru_cache(None)
def dissections(p):
    if len(p)==2: return ((),)
    out=[]
    for s in range(1,len(p)-1):
        for mid in combinations(p[1:-1],s):
            root=(p[0],)+mid+(p[-1],)
            intervals=[p[p.index(a):p.index(b)+1] for a,b in zip(root,root[1:])]
            for children in product(*(dissections(q) for q in intervals)):
                out.append((root,)+sum(children,()))
    return tuple(out)
def caps(W):
    k=len(W[0]); out={}
    for regions in dissections(tuple(range(k))):
        code=0
        for i,w in enumerate(W):
            if all(len({w[v] for v in p})<=3 and
                   all(w[v]!=w[p[j-1]] for j,v in enumerate(p)) for p in regions):
                code |= 1<<i
        assert code
        out.setdefault(code,regions)
    return out
CL,CR=caps(WL),caps(WR)
def active0(p,W,idx):
    E=edges(F[i] for i in idx)
    return sum(1<<j for j,w in enumerate(W)
               if all(w[p.index(u)]!=w[p.index(v)] for u,v in E))
l0,r0=active0(L,WL,left0),active0(R,WR,right0)
assert l0 in CL and r0 in CR
def stats(l,r):
    sub=np.ix_(list(bits(l)),list(bits(r)))
    b=cells[sub].sum(axis=(0,1))
    v=np.bitwise_or.reduce(sflag[sub].reshape(-1,len(shared_words)),axis=0)
    return list(map(int,b)),list(map(int,v))
basebins,baseflags=stats(l0,r0)
print("ORIGINAL full_touched_union_bins",basebins,"shared_flags",
      dict(zip(map(str,shared_words),baseflags)))
assert baseflags.count(3)==1 and baseflags.count(7)==4

Ebare=set(edges(bare))
def valid_actual(p,regions):
    return not ((set.union(*(cycle(tuple(p[v] for v in q)) for q in regions))-cycle(p))&Ebare)
def actual(W,p,cap):
    # If two dissections induce the same relation, don't drop a relation
    # merely because its first representative has a parallel edge.
    if all(valid_actual(p,r) for r in cap.values()): return cap
    out={}
    for reg in dissections(tuple(range(len(p)))):
        if not valid_actual(p,reg):continue
        code=sum(1<<i for i,w in enumerate(W) if all(len({w[v] for v in q})<=3 and
                 all(w[v]!=w[q[j-1]] for j,v in enumerate(q)) for q in reg))
        out.setdefault(code,reg)
    return out
AL,AR=actual(WL,L,CL),actual(WR,R,CR)
def make(l,r):
    fs=bare[:]; n=28
    for p,regions in ((L,AL[l]),(R,AR[r])):
        for q in regions:
            q=tuple(p[v] for v in q)
            if len(q)==3: fs.append(q)
            else:
                for j,v in enumerate(q): fs.append((q[j-1],v,n))
                n+=1
    m=[i for i,f in enumerate(fs) if not set(f)&set(A+B)]
    assert m==list(range(len(bare),len(fs)))
    es=edges(fs)
    assert n-len(es)+len(fs)==1 and set(es.values())=={1,2}
    assert {v for i in m for v in fs[i]}==set(range(n))-set(A+B)
    adj=[set() for _ in range(n)]
    for v,w in es: adj[v].add(w);adj[w].add(v)
    for i in m:
        z=len(adj);adj.append(set(fs[i]))
        for v in fs[i]:adj[v].add(z)
    with Solver(name='g3',bootstrap_with=formula(len(adj),range(len(adj)),adj)) as s:
        sat=s.solve();word=None
        if sat:
            model=set(s.get_model())
            word=[next(c for c in range(4) if lit(v,c) in model) for v in range(len(adj))]
            assert all(len({word[w] for w in S})>=min(3,len(S)) for S in adj)
    return fs,m,sat,word and ''.join(map(str,word))

T=Counter(); fewest=None
for l in AL:
    for r in AR:
        b,s=stats(l,r)
        if not b[3]:
            print("EMPTY",b,"F,M,original_SAT,witness",make(l,r),flush=True)
            raise SystemExit
        T['pairs']+=1; T['lost_shared']+=3 in s
        T['two_sided']+=bool(b[1] and b[2])
        T['joint']+=b[3];T['total']+=sum(b)
        if fewest is None or b[3]*fewest[1]<sum(b)*fewest[0]:
            fewest=(b[3],sum(b),l,r,b,s)
print("ACTUAL_RELATIONS",len(AL),len(AR),"over_dissection_counts",
      len(dissections(tuple(range(len(L))))),len(dissections(tuple(range(len(R))))),
      dict(T),"min_joint_fraction",fewest[:2],"bins",fewest[4],
      "min_original_SAT_witness",make(fewest[2],fewest[3])[2:])

# Infinite-family certificate: by the Four Color Theorem the true boundary
# relation of ANY properly colored triangulated disk must hit every cap
# relation. An obstruction would select hitting sets on both sides whose
# Cartesian product contains no winning cell (even after relative relabeling).
# One all-winning cap rectangle is a short checkable special case.
badright=[sum(1<<j for j in range(len(WR)) if not win[i,j]) for i in range(len(WL))]
rect=None
for l in sorted(CL,key=int.bit_count):
    bad=0
    for i in bits(l): bad|=badright[i]
    for r in sorted(CR,key=int.bit_count):
        if not bad&r:
            rect=(l,r);break
    if rect:break
if rect:
    l,r=rect
    print("UNIVERSAL_RECTANGLE",
          "left_cap",CL[l],"right_cap",CR[r],"left_words",l.bit_count(),
          "right_words",r.bit_count(),"all_cells_win",bool(win[np.ix_(list(bits(l)),list(bits(r)))].all()))
else:
    nL=len(WL)
    sides=[(0,CL),(nL,CR)]
    requires=[[off+i+1 for i in bits(code)] for off,cap in sides for code in cap]
    incompatible=[[-i-1,-nL-j-1] for i in range(nL) for j in range(len(WR)) if win[i,j]]
    with Solver(name='g3',bootstrap_with=incompatible) as s:
        sw=nL+len(WR)+1
        for k,cl in enumerate(requires): s.add_clause([-(sw+k)]+cl)
        acts=list(range(sw,sw+len(requires)))
        sat=s.solve(assumptions=acts)
        print("ABSTRACT_OBSTRUCTION_SAT",sat,"hit_clauses",len(requires),"forbidden_pairs",len(incompatible))
        if not sat:
            core=s.get_core()
            for a in core[:]:
                if not s.solve(assumptions=[b for b in core if b!=a]): core.remove(a)
            cs=list(CL.items())+list(CR.items())
            print("UNIVERSAL_HITTING_CORE",len(core),
                  [('left' if a-sw<len(CL) else 'right',cs[a-sw][1]) for a in core])
        else:
            model=set(s.get_model())
            print("ABSTRACT_ONLY",
                  [WL[i] for i in range(nL) if i+1 in model],
                  [WR[j] for j in range(len(WR)) if nL+j+1 in model])
```

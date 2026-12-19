```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver

@lru_cache(None)
def triang(poly):
    if len(poly) < 3:
        return ((),)
    return tuple(a+b+((poly[0],poly[j],poly[-1]),)
                 for j in range(1,len(poly)-1)
                 for a in triang(poly[:j+1]) for b in triang(poly[j:]))

@lru_cache(None)
def words(n):
    if n == 0:
        return ((),)
    return tuple(w+(c,) for w in words(n-1)
                 for c in range(min(4,max(w,default=-1)+2)))

W = words(6)
proper = np.array([all(a!=b for a,b in zip(w,w[1:])) for w in W])
path = {(i,i+1) for i in range(5)}
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

@lru_cache(None)
def setup(n):
    ww = words(n)
    C = np.array(ww,dtype=np.uint8)
    col = 1 << C
    starts = [k for k in range(len(ww)) if not k or ww[k][:6]!=ww[k-1][:6]]
    assert [ww[k][:6] for k in starts] == list(W)
    return C,col,starts+[len(ww)]

@lru_cache(None)
def rainbow(n,f):
    C,_,_ = setup(n)
    x,y,z = C[:,f].T
    return ((x!=y)&(y!=z)&(x!=z)).astype(np.uint16)

pc = np.array([i.bit_count() for i in range(16)],np.uint8)
@lru_cache(None)
def deficient(n,nb):
    col = setup(n)[1]
    return (pc[np.bitwise_or.reduce(col[:,nb],axis=1)] < min(3,len(nb))).astype(np.uint16)

@lru_cache(None)
def guardspace(t):
    m = 1 << t
    one = (1 << m)-1
    has = [sum(1 << s for s in range(m) if s >> i & 1) for i in range(t)]
    # sub[R] has a bit for each guard specification contained in R.
    sub = [1]
    for i in range(t):
        sub += [s | (s << (1 << i)) for s in sub]
    return m,one,has,sub

def rows_to_array(rows,m):
    b = b''.join(q.to_bytes((m+7)//8,'little') for q in rows)
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8).reshape(len(rows),-1),
                         axis=1,bitorder='little')[:,:m]

def evaluate(fs,n):
    t = len(fs)
    m,one,has,sub = guardspace(t)
    C,_,starts = setup(n)
    E = edges(fs)
    bad = np.zeros(len(C),np.uint16)
    rain = np.zeros(len(C),np.uint16)
    for i,f in enumerate(fs):
        rain |= rainbow(n,tuple(sorted(f))) << i
    repair = [one]
    for v in range(n):
        nb = tuple(sorted(b if a==v else a for a,b in E if v in (a,b)))
        bad |= deficient(n,nb) << v
        hit = 0
        for i,f in enumerate(fs):
            if v in f:
                hit |= has[i]
        repair += [x & hit for x in repair]
    # A guard requires a rainbow triangle. Giving it the fourth color
    # satisfies all three corners simultaneously. If an unsatisfied bare
    # vertex has no selected incident guard, its neighborhood is unchanged.
    # Thus repair[D] & sub[R] is exact, not a proper-coloring restriction.
    jb,cb,ib = [],[],[]
    rr,dd = rain.tolist(),bad.tolist()
    for lo,hi in zip(starts,starts[1:]):
        joint = common = 0
        for h in range(lo,hi):
            s,d = sub[rr[h]],dd[h]
            joint |= s & repair[d]
            common |= s & repair[d & ~63]
        separate = common ^ joint
        if separate:
            for k in range(6):
                possible = 0
                keep = ~63 | (1 << k)
                for h in range(lo,hi):
                    possible |= sub[rr[h]] & repair[dd[h] & keep]
                separate &= possible
                if not separate:
                    break
        jb.append(joint)
        cb.append(common)
        ib.append(separate)
    return tuple(rows_to_array(x,m) for x in (jb,cb,ib))

def realize(fs,n,mask):
    out=[]
    for i,f in enumerate(fs):
        if mask >> i & 1:
            out.extend((a,b,n+i) for a,b in combinations(f,2))
        else:
            out.append(f)
    return out

def independent_words(fs):
    E = edges(fs)
    verts = sorted(set.union(*(set(f) for f in fs)))
    def X(v,c):
        return 1+4*v+c
    clauses=[]
    for v in verts:
        clauses.append([X(v,c) for c in range(4)])
        clauses.extend([-X(v,c),-X(v,d)] for c,d in combinations(range(4),2))
        nb = [b if a==v else a for a,b in E if v in (a,b)]
        for avoid in combinations(range(4),min(3,len(nb))-1):
            clauses.append([X(u,c) for u in nb for c in range(4) if c not in avoid])
    got=[]
    witness=None
    with Solver(name='g3',bootstrap_with=clauses) as s:
        for w in W:
            if s.solve(assumptions=[X(i,c) for i,c in enumerate(w)]):
                got.append(w)
                if witness is None:
                    model=set(s.get_model())
                    witness={v:next(c for c in range(4) if X(v,c) in model) for v in verts}
                    assert all(len({witness[b if a==v else a] for a,b in E if v in (a,b)})
                               >= min(3,sum(v in e for e in E)) for v in verts)
    return got,witness

counts=Counter()
mins=Counter()
best=None
near=None
for p,q in [(6,7),(7,7)]:
    A,B = triang(tuple(range(p))),triang(tuple(range(q)))
    print("Cores",p,q,len(A),len(B),flush=True)
    for i,a in enumerate(A):
        ea=edges(a)
        for j,b0 in enumerate(B):
            if p==q and j<i:
                continue
            # Reversal of the path permutes the full polygon-triangulation
            # catalogue, including its face markings; one need not double it.
            b=tuple(tuple(v if v<6 else v+p-6 for v in f) for f in b0)
            if ea & edges(b) != path:
                counts['core_pairs_excluded_duplicate_edge']+=1
                continue
            fs=a+b
            n=p+q-6
            J,C,I=evaluate(fs,n)
            joint=J.sum(axis=0,dtype=np.int32)
            cm=C.sum(axis=0,dtype=np.int32)
            sep=I.sum(axis=0,dtype=np.int32)
            pr=J[proper].sum(axis=0,dtype=np.int32)
            assert np.all(J<=C) and not (I & J).any()
            counts['admissible_core_pairs']+=1
            counts['marked_pairs']+=len(joint)
            counts['common_word_cases']+=int(cm.sum())
            counts['joint_word_cases']+=int(joint.sum())
            counts['separate_not_joint_cases']+=int(sep.sum())
            counts['proper_path_separate_not_joint_cases']+=int(I[proper].sum())
            counts['marked_pairs_with_separate_conflict']+=int((sep>0).sum())
            counts['no_proper_path_solution']+=int((pr==0).sum())
            counts['no_unrestricted_solution']+=int((joint==0).sum())
            mins.update(map(int,joint))
            s=int(np.lexsort((-sep,pr,joint))[0])
            key=(int(joint[s]),int(pr[s]),-int(sep[s]))
            if best is None or key<best[0]:
                best=(key,fs,n,s,a,b,int(cm[s]),J[:,s].copy(),I[:,s].copy())
            k=int(np.argmax(sep))
            if near is None or sep[k]>near[0]:
                near=(int(sep[k]),fs,n,k,int(cm[k]),int(joint[k]),int(pr[k]),
                      [W[l] for l in np.flatnonzero(I[:,k])][:4])
            if not joint.min():
                f=realize(fs,n,s)
                incidence=Counter(tuple(sorted(e)) for tri in f for e in combinations(tri,2))
                import networkx as nx
                outer=nx.cycle_basis(nx.Graph([e for e,h in incidence.items() if h==1]))
                assert len(outer)==1 and set(incidence.values())=={1,2}
                assert len(set.union(*(set(tri) for tri in f)))-len(incidence)+len(f)==1
                assert independent_words(f)[0]==[]
                print("ZERO unrestricted maps, outer",outer[0],"bounded triangles",f)
                raise SystemExit
print("Totals:",dict(counts))
print("Lowest joint orbit counts and frequencies:",sorted(mins.items())[:12])
key,fs,n,s,a,b,cm,J,I=best
got,z=independent_words(realize(fs,n,s))
assert got==[W[k] for k in np.flatnonzero(J)]
print("Narrowest: bare triangles on each side",a,b,"guarded (zero-based across both)",
      [i for i in range(len(fs)) if s>>i&1],"common/joint/proper/separate-only",
      cm,key[0],key[1],-key[2],"independent witness",z)
print("Strongest separate-not-joint case (count, bare faces, bare order, guard mask, common, joint, proper, example words):",near)
```

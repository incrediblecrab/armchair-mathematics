```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

V = range(14)
A, B = set(range(7)), set(range(7,14))
K, L, S = {7,11,12}, {1,5,6}, {4,13}
pairs = [(u,v) for u in V for v in V if u != v]
idx = {e:i+1 for i,e in enumerate(pairs)}

def exactly(s, vs, k):
    for c in combinations(vs,k+1):
        s.add_clause([-x for x in c])
    for c in combinations(vs,len(vs)-k+1):
        s.add_clause(list(c))

def first_bad_cut(edges):
    out = [set() for _ in V]
    for u,v in edges:
        out[u].add(v)
    for k in range(3):
        for sep in combinations(V,k):
            live = set(V)-set(sep)
            for x in sorted(live):
                seen, todo = {x}, [x]
                while todo:
                    new = (out[todo.pop()] & live)-seen
                    seen.update(new)
                    todo.extend(new)
                if seen != live:
                    return seen, live-seen
    return None

def seed(extra):
    H = {(7,0),(8,0),(8,1),(9,2),(10,3),(11,4),(12,4),(13,5),(13,6),extra}
    bypass = {(11,12),(12,4),(11,7),(7,0),(0,3),(3,4),
              (11,13),(13,5),(5,2),(2,4)}
    with Solver(name='g3') as s:
        for u,v in pairs:
            e = u,v
            if e in (H | bypass):
                s.add_clause([idx[e]])
            if ((u in B and v in A and e not in H)
                or (u in K and v not in K|S and e!=(7,0))
                or (v in L and u not in L|S and e!=(8,1))):
                s.add_clause([-idx[e]])
        for x in V:
            exactly(s,[idx[e] for e in pairs if e[0]==x],3+(x in B))
            exactly(s,[idx[e] for e in pairs if e[1]==x],3+(x in A))
        def feasible(prefix):
            while s.solve(assumptions=prefix):
                m=set(s.get_model())
                E={e for e in pairs if idx[e] in m}
                bad=first_bad_cut(E)
                if bad is None:
                    return E
                U,W=bad
                s.add_clause([idx[u,v] for u in sorted(U) for v in sorted(W)])
            return None
        if feasible([]) is None:
            return None
        prefix=[]
        for e in pairs:
            i=idx[e]
            prefix.append(i if feasible(prefix+[i]) is not None else -i)
        E=feasible(prefix)
        assert len(E)==49 and first_bad_cut(E) is None
        return sorted(E),H

def screen(E,H):
    m=len(E)
    row=[[] for _ in V]
    for i,(u,v) in enumerate(E):
        row[u].append((1<<v,1<<i))
    certificates={e:set() for e in H}
    hm=sum(1<<i for i,e in enumerate(E) if e in H)
    full=(1<<14)-1
    # With endpoints retained a smaller separator can always be padded to size two.
    for a,b in combinations(V,2):
        live=full^(1<<a)^(1<<b)
        U=(live-1)&live
        while U:
            W=live^U
            r=U
            cross=0
            while r:
                bit=r&-r
                r^=bit
                for v,i in row[bit.bit_length()-1]:
                    if v&W:
                        cross|=i
                if cross.bit_count()>4:
                    break
            if cross.bit_count()<=4:
                h=cross&hm
                while h:
                    t=h&-h
                    h^=t
                    certificates[E[t.bit_length()-1]].add(cross^t)
            U=(U-1)&live
    cs=[]
    for i,e in enumerate(E):
        if e in H:
            kept=[]
            for x in sorted(certificates[e],key=lambda x:(x.bit_count(),x)):
                if not any((y&x)==y for y in kept):
                    kept.append(x)
            cs.append((1<<i,kept))
    bad={}
    for inds in combinations(range(m),3):
        if len({E[i][0] for i in inds})<3 or len({E[i][1] for i in inds})<3:
            continue
        t=sum(1<<i for i in inds)
        bad[t]=sum(bit for bit,dom in cs if not bit&t and
                   not any(x&t==x for x in dom))
    hist=Counter(x.bit_count() for x in bad.values())
    ct=Counter()
    examples=[]
    for inds in combinations(range(m),4):
        if len({E[i][0] for i in inds})<4 or len({E[i][1] for i in inds})<4:
            continue
        bits=[1<<i for i in inds]
        q=sum(bits)
        defects=[bad[q^b] for b in bits]
        ct['ordered']+=24
        for c in range(4):
            rem=0
            for j in range(4):
                if c!=j:
                    rem |= defects[j]
            if not rem&~q:
                ct['pass_globally_fixed']+=6
            if not rem:
                ct['pass_all_locally_fixed']+=6
                if len(examples)<3:
                    examples.append([E[inds[c]]]+[E[inds[j]] for j in range(4) if j!=c])
    print("triple local removable-heavy histogram",sorted(hist.items()))
    print("ordered distinct-tail/distinct-head quadruples",dict(ct),"examples",examples)

for extra in [(9,3),(10,2)]:
    result=seed(extra)
    print("extra heavy arc",extra,"compatible seed exists",result is not None)
    if result is not None:
        E,H=result
        print("lexicographically first compatible strong seed, outgoing masks",
              [sum(1<<v for u,v in E if u==x) for x in V],flush=True)
        screen(E,H)
```

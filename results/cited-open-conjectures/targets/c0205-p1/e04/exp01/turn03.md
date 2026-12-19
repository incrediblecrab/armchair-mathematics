```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
import numpy as np

V = tuple(range(7))
F = 127
pc = int.bit_count

# Count possible sizes of a cut X|S|Y having no light exit and at most
# one heavy exit. This relaxation does not assume the degree-three cap.
for k in range(3):
    stages = Counter()
    survivors = []
    for sa in range(k+1):
        sb = k-sa
        for xa in range(8-sa):
            ya = 7-sa-xa
            for xb in range(8-sb):
                yb = 7-sb-xb
                if not xa+xb or not ya+yb:
                    continue
                stages["partitions"] += 1
                # Nonempty X_A needs >=3-sa outgoing ports, and nonempty
                # Y_B needs >=3-sb incoming ports. Their matching edges
                # must be disjoint, or one of them is a light exit.
                if (3-sa if xa else 0)+(3-sb if yb else 0)>3:
                    continue
                stages["after ports"] += 1
                # X entirely in B: count all 4*xb outgoing arcs.
                # Y entirely in A: count all 4*ya incoming arcs.
                if not xa and 4*xb > comb(xb,2)+k*xb+1:
                    continue
                if not yb and 4*ya > comb(ya,2)+k*ya+1:
                    continue
                stages["after internal capacity"] += 1
                # With no light exit, any y in Y_B receives from at most
                # 6-xb other B vertices and one matching port. Reversal
                # gives the analogous upper bound on outdegree in X_A.
                if yb and 7-xb<3 or xa and 7-ya<3:
                    continue
                stages["after light degrees"] += 1
                # If only the B->A direction remains, each deleted vertex
                # can cover at most four of the ten heavy arcs.
                if xa==yb==0 and 10-4*k>1:
                    continue
                survivors.append((xa,sa,ya,xb,sb,yb))
    print("separator size, cut-size tuples after successive tests, survivors:",
          k, dict(stages), survivors, flush=True)
    assert not survivors

def half_types():
    holesets = [[(0,1),(2,3),(4,5)],[(0,1),(1,2),(3,4)],
                [(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2)]]
    idx = np.arange(1<<18,dtype=np.uint32)
    groups = defaultdict(Counter)
    examples = {}
    for holes in holesets:
        edges = [e for e in combinations(V,2) if e not in holes]
        pos = {e:i for i,e in enumerate(edges)}
        deg = np.array([sum(v in e for e in edges) for v in V])
        d = np.zeros((len(idx),7),dtype=np.int8)
        for k,(i,j) in enumerate(edges):
            t = ((idx>>k)&1).astype(np.int8)
            d[:,i] += 1-t
            d[:,j] += t
        m = 4-deg+d
        valid = np.flatnonzero(((d>=2)&(d<=3)&(m>=0)&(m<=3)).all(axis=1))
        aut = []
        for p in permutations(V):
            if {tuple(sorted((p[i],p[j]))) for i,j in holes}!=set(holes):
                continue
            bits = [1<<pos[tuple(sorted((p[i],p[j])))] for i,j in edges]
            aut.append((sum(t for t,(i,j) in zip(bits,edges) if p[i]>p[j]),bits))
        seen = set()
        for z in map(int,valid):
            if z in seen:
                continue
            ones = [i for i in range(18) if z>>i&1]
            for flip,mp in aut:
                seen.add(flip ^ sum(mp[i] for i in ones))
            g = [0]*7
            for k,(i,j) in enumerate(edges):
                if z>>k&1:
                    i,j=j,i
                g[i] |= 1<<j
            order = sorted(V,key=lambda i:(-int(m[z,i]),pc(g[i])!=2,i))
            margin = tuple(int(m[z,i]) for i in order)
            g = tuple(sum(1<<j for j in V if g[i]>>order[j]&1) for i in order)
            ports = tuple(i for i in V if pc(g[i])==2)
            P = sum(1<<i for i in ports)
            assert len(ports)==3 and sum(margin)==10
            un = [0]*128
            good,weak = True,False
            for x in range(1,128):
                t = x & -x
                un[x] = un[x^t] | g[t.bit_length()-1]
                b = un[x] & ~x
                # Exactly N_D^+(X) for X contained in A; reversed on B.
                if pc(b)+pc(P&x)<3:
                    good=False
                if pc(b)<=1 and (x|b)!=F:
                    weak=True
            key = margin,ports
            groups[key][good,weak] += 1
            examples.setdefault((key,good,weak),g)
        assert len(seen)==len(valid)
    return groups,examples

groups,examples = half_types()
summary = sum(groups.values(), Counter())
assert sum(summary.values())==2553
print("cap-three half-orbits by (passes port inequalities, fails strong connectivity after a single deletion):",
      dict(summary),"margin/port groups:",len(groups),flush=True)

@lru_cache(None)
def matrices(rows,cols):
    # All simple matrices, marking forest membership; a cyclic prefix
    # continues enumeration but no longer needs a component partition.
    r = sum(x>0 for x in rows)
    rem = list(cols)
    opts = [tuple(combinations([j for j in V if cols[j]],x)) for x in rows[:r]]
    masks,forest = [],[]
    def visit(i,cc,mask):
        if i==r:
            masks.append(mask)
            forest.append(cc is not None)
            return
        for J in opts[i]:
            if any(not rem[j] for j in J):
                continue
            for j in J:
                rem[j]-=1
            if max(rem)<=r-i-1:
                nxt = None
                if cc is not None:
                    touched = {cc[j] for j in J}
                    if len(touched)==len(J):
                        nxt = tuple(7+i if x in touched else x for x in cc)
                visit(i+1,nxt,mask | (sum(1<<j for j in J)<<(7*i)))
            for j in J:
                rem[j]+=1
    visit(0,V,0)
    return np.array(masks,dtype=np.uint64),np.array(forest,dtype=np.bool_)

def tr(g):
    return tuple(sum(1<<i for i in V if g[i]>>j&1) for j in V)

@lru_cache(None)
def cuts(g):
    un = [0]*128
    for x in range(1,128):
        b=x&-x
        un[x]=un[x^b]|g[b.bit_length()-1]
    result=[[],[],[]]
    for s in range(128):
        k=pc(s)
        if k>2:
            continue
        x=live=F^s
        while True:
            y=live^x
            if not un[x]&y:
                result[k].append((x,y))
            if not x:
                break
            x=(x-1)&live
    return result

def rectangles(a,b,ports,rows,cols):
    # Independent exact check for the 32 priority pairs: retain ALL side
    # sizes, not just large sides. Index b is normalized in reverse.
    result=set()
    ac,bc=cuts(a),cuts(b)
    cm=[sum(cols[i] for i in V if v>>i&1) for v in range(128)]
    rm=[sum(rows[i] for i in V if v>>i&1) for v in range(128)]
    for k in range(3):
        for u,v in ac[k]:
            for w,t in bc[2-k]:
                if not (u|t) or not (v|w):
                    continue
                if any((u>>i&1) and (w>>j&1) for i,j in ports):
                    continue
                if cm[v]+rm[t]<=11:
                    result.add(sum(v<<(7*i) for i in V if t>>i&1))
    return result

counts=Counter()
priority=Counter()
keys=sorted(groups)
for ka,kb in combinations_with_replacement(keys,2):
    ma,pa=ka
    mb,pb=kb
    ga,gb=groups[ka],groups[kb]
    mult=1 if ka==kb else 2
    w=sum(ga.values())*sum(gb.values())*mult
    sw=sum(n for (good,_),n in ga.items() if good)*sum(n for (good,_),n in gb.items() if good)*mult
    can_prioritize=(priority["pairs"]<32 and sw and (ga[True,True] or gb[True,True]))
    # Fix one labeling per internal orientation orbit. Count the two side
    # roles as ordered; do not identify completions under automorphisms.
    masks,ff=matrices(mb,ma)
    if can_prioritize:
        a=examples[ka,True,bool(ga[True,True])]
        b=examples[kb,True,bool(gb[True,True])]
    these=Counter()
    for perm in permutations(pb):
        ports=tuple(zip(pa,perm))
        forbidden=sum(1<<(7*j+i) for i,j in ports)
        ok=(masks&np.uint64(forbidden))==0
        n=int(np.count_nonzero(ok))
        nf=int(np.count_nonzero(ok&ff))
        counts["degree and no opposite"]+=w*n
        counts["also forest"]+=w*nf
        counts["strong before forest"]+=sw*n
        counts["strong and forest, score 0"]+=sw*nf
        if can_prioritize and nf:
            m=masks[ok&ff]
            for rect in rectangles(a,b,ports,mb,ma):
                x=m&np.uint64(rect)
                assert np.all(x!=0) and np.all((x&(x-np.uint64(1)))!=0)
            these["positive matchings"]+=1
            these["forest completions checked"]+=nf
    if these:
        priority.update(these)
        priority["pairs"]+=1
        priority["matchings tried"]+=6
print("32 inequivalent, forest-feasible weak-side pairs, direct rectangle checks of every completion:",
      dict(priority),flush=True)
print("exhaustive capped census over ordered pairs of half-orbit reps and six port bijections:",
      dict(counts),flush=True)
assert priority["pairs"]==32
```

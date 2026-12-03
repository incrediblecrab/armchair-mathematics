```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
import numpy as np

def adjacency(faces):
    g = {}
    for a,b,c in faces:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            g.setdefault(x,set()).update((y,z))
    return g

base = [tuple(map(int,s)) for s in "016 024 046 146 248 357 358 578".split()]
fills = ((2,0),(3,0),(3,1))
def cap(m,rot):
    a,x,b,y = (1,4,8,7) if not rot else (4,8,7,1)
    path = (x,*range(20,20+m-1),y)
    return [(pole,u,v) for u,v in zip(path,path[1:]) for pole in (a,b)]
assert {frozenset(f) for f in cap(2,0)} == {frozenset(f) for f in cap(2,1)}

@lru_cache(None)
def capdata(t):
    m,rot = fills[t]
    triangles = cap(m,rot)
    faces = [(22+i,f[j],f[(j+1)%3]) for i,f in enumerate(triangles) for j in range(3)]
    vertices = (1,4,8,7,*range(20,20+m-1))
    by_rim = {}
    for vals in product(range(4),repeat=len(vertices)):
        rim = vals[:4]
        if rim in by_rim:
            continue
        c = dict(zip(vertices,vals))
        for i,f in enumerate(triangles):
            colors = {c[v] for v in f}
            if len(colors) != 3:
                break
            c[22+i] = 6-sum(colors)
        else:
            by_rim[rim] = c
    return faces,by_rim

def swap(c,b):
    return 1-c if b and c<2 else c

def bits(s):
    return sum(1<<c for c in set(s))

def make_half(P,j,t):
    # The unique triangle on 17 has tip P[j]; on each side the fan is forced.
    faces,rims = capdata(t)
    g = adjacency(base+faces+[(1,7,P[j])]+[
        (u,v,1 if i<j else 7) for i,(u,v) in enumerate(zip(P,P[1:]))])
    S = set(P)
    assert all(len(g[v])>=3 and (g[v]&S)==set(P[max(0,i-1):i]+P[i+1:i+2])
               for i,v in enumerate(P))
    rows = {}
    for b in (0,1):
        chosen = {}
        for (h,f,e,l),capcolors in rims.items():
            if any(len(set(s))<3 for s in ((0,f,e),(b,l,e),(0,h,f))):
                continue
            # 2,5,6 do not affect any interior seam mask. These choices
            # saturate both endpoints for every feasible choice of hub colors.
            c = dict(capcolors)
            c.update({0:0,3:b,2:0,5:b,6:0})
            assert all(len({c[u] for u in g[v] if u in c})>=min(3,len(g[v]))
                       for v in g.keys()-S)
            M = tuple(bits(c[u] for u in g[v]-S) for v in P)
            assert min(M[0].bit_count(),M[-1].bit_count())>=3
            chosen.setdefault(M[1:-1],(M,c))
        rows[b,False] = list(chosen.values())
        rows[b,True] = [(tuple(bits(swap(x,b) for x in range(4) if m>>x&1)
                                for m in M[::-1]), {v:swap(x,b) for v,x in c.items()})
                        for M,c in chosen.values()]
    return g,rows

def experiment(k):
    P = (0,*range(9,9+k),3)
    specs = list(product(range(k+2),range(3)))
    halves = {s:make_half(P,*s) for s in specs}
    inside = list(product(range(4),repeat=k))
    n = len(inside)
    ALL = (1<<n)-1
    lut = np.array([m.bit_count()>=3 for m in range(16)])
    tests = {}
    for b in (0,1):
        words = np.array([(0,*w,b) for w in inside],dtype=np.uint8)
        neighbor = (1<<words[:,:-2]) | (1<<words[:,2:])
        tests[b] = [[int.from_bytes(np.packbits(lut[neighbor[:,i]|m],bitorder='little'),
                                    'little') for m in range(16)] for i in range(k)]
    @lru_cache(None)
    def good(b,private):
        r = ALL
        for i,m in enumerate(private):
            r &= tests[b][i][m]
        return r
    def solo(b,rows):
        r = 0
        for M,_ in rows:
            r |= good(b,M[1:-1])
        return r
    def decode(b,mask):
        idx = (mask & -mask).bit_length()-1
        return (0,*inside[idx],b)
    def audit(A,B,rev,b,word):
        gs = [halves[A][0],halves[B][0]]
        for M,c in halves[A][1][b,False]:
            for N,d in halves[B][1][b,rev]:
                z = [bits(word[h] for h in (i-1,i+1) if 0<=h<len(P)) for i in range(len(P))]
                if not all((u|v|w).bit_count()>=3 for u,v,w in zip(M,N,z)):
                    continue
                G,C = {},{}
                for side,(g,private) in enumerate(zip(gs,(c,d))):
                    loc = P[::-1] if side and rev else P
                    names = {v:('p',i) for i,v in enumerate(loc)}
                    names.update({v:(side,v) for v in g if v not in names})
                    color = dict(private)
                    assert all(color[v]==x for v,x in zip(loc,word) if v in color)
                    color.update(zip(loc,word))
                    for v,us in g.items():
                        key = names[v]
                        assert C.setdefault(key,color[v])==color[v]
                        G.setdefault(key,set()).update(names[u] for u in us)
                assert all(len({C[u] for u in us})>=min(3,len(us)) for us in G.values())
                return (tuple(u|w for u,w in zip(M,z)),tuple(v|w for v,w in zip(N,z)))
        raise AssertionError("bitset witness did not reconstruct")

    for rev in (False,True):
        universal = [ALL,ALL]
        total = disjoint = maskmiss = nosolo = rejected = repaironly = 0
        worst = (4**(k+2)+1,None)
        repair_example = badword_example = None
        for A,B in combinations_with_replacement(specs,2):
            total += 1
            common = accepted = independent = 0
            witness = None
            for b,multiplicity in ((0,4),(1,12)):
                L,R = halves[A][1][b,False],halves[B][1][b,rev]
                pre = ALL if L and R else 0
                ok = 0
                for M,_ in L:
                    for N,_ in R:
                        ok |= good(b,tuple(u|v for u,v in zip(M[1:-1],N[1:-1])))
                        if ok==ALL:
                            break
                    if ok==ALL:
                        break
                alone = solo(b,L) & solo(b,R)
                assert not (alone & ~ok)
                universal[b] &= ok
                common += multiplicity*pre.bit_count()
                accepted += multiplicity*ok.bit_count()
                independent += multiplicity*alone.bit_count()
                if ok and witness is None:
                    witness = b,decode(b,ok)
                if repair_example is None and ok & ~alone:
                    w = decode(b,ok & ~alone)
                    repair_example = (A,B,w,audit(A,B,rev,b,w))
                if badword_example is None and pre & ~ok:
                    badword_example = (A,B,decode(b,pre & ~ok))
            if witness is not None:
                audit(A,B,rev,*witness)
            else:
                print("CANDIDATE",k,A,B,rev,"common labeled words",common,flush=True)
            disjoint += common==0
            maskmiss += common>0 and accepted==0
            nosolo += independent==0
            rejected += common-accepted
            repaironly += accepted-independent
            if accepted<worst[0]:
                worst = accepted,(A,B)
        uw = next((decode(b,v) for b,v in enumerate(universal) if v),None)
        print("k",k,"reversed",rev,"halves",len(specs),"pairs",total,
              "disjoint/maskmiss/no-independent", (disjoint,maskmiss,nosolo),
              "common-but-rejected/repair-only labeled pair-words",(rejected,repaironly),
              "min accepted labeled words and pair",worst,
              "universal labeled words",4*universal[0].bit_count()+12*universal[1].bit_count(),
              "first universal",uw,flush=True)
        if k in (1,6):
            print("repair example (specs,word,joint half masks)",repair_example,
                  "incompatible common word example",badword_example,flush=True)
    good.cache_clear()

for k in range(1,7):
    experiment(k)
```

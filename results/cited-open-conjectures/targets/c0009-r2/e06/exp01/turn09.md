```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from threading import Timer
from pysat.solvers import Cadical195
from pysat.formula import CNF

# All seven K24 branches are checked. Obtain a directly checkable K23
# certificate for the matching lower bound, without relying on Table 8.
def first_red_path(b, vs):
    n = len(vs)
    L = {(i,i): (x,) for i,x in enumerate(vs)}
    R = L.copy()
    for d in range(1,n):
        for i in range(n-d):
            j = i+d
            x,y = vs[i],vs[j]
            l,r = L[i,j-1],R[i+1,j]
            L[i,j],R[i,j] = l,r
            if not (b[x] >> y & 1):
                if 1+len(r) > len(l): L[i,j] = (x,)+r
                if 1+len(l) > len(r): R[i,j] = (y,)+l
            for p in (L[i,j],R[i,j]):
                if len(p)>=8: return p[:8]
    return ()

def certify(b, vs):
    assert len(vs)==23 and tuple(sorted(vs))==tuple(vs)
    blue = [[(b[x]>>y)&1 for y in vs] for x in vs]
    mask = sum(blue[i][j]<<k for k,(i,j) in enumerate(combinations(range(23),2)))
    direct=reflected=n8=cycles=n4=0
    for a,c,e,g,h,f,d,z in combinations(range(23),8):
        n8+=1
        direct+=not (blue[a][z] or blue[z][c] or blue[c][d] or blue[d][e] or
                     blue[e][f] or blue[f][g] or blue[g][h])
        reflected+=not (blue[z][a] or blue[a][d] or blue[d][c] or blue[c][f] or
                        blue[f][e] or blue[e][h] or blue[h][g])
    for i,j,k,l in combinations(range(23),4):
        n4+=1
        cycles+=blue[i][j]*blue[j][k]*blue[k][l]*blue[l][i]
    print("K23 lex-pair LSB blue mask",hex(mask),"blue edges",mask.bit_count(),
          "8-subsets/direct/reflected",n8,direct,reflected,
          "4-subsets/perimeters",n4,cycles,flush=True)
    assert (n8,direct,reflected,n4,cycles)==(490314,0,0,8855,0)
    blocks=[]
    for i in range(23):
        if blocks and blue[blocks[-1][0]]==blue[i]: blocks[-1].append(i)
        else: blocks.append([i])
    print("consecutive red-clique twin block sizes",[len(g) for g in blocks],
          "blue quotient edges",[(i,j) for i,j in combinations(range(len(blocks)),2)
                                 if blue[blocks[i][0]][blocks[j][0]]],flush=True)

def find():
    rows = [int(x,16) for x in (
        "550007e 27fc 5500078 27f0 27e0 5500040 5500000 ef00 ee00 fc00 "
        "3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000 2a80000 "
        "2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0").split()]
    b = [0]*27
    for i,j in combinations(range(27),2):
        if not (rows[i]>>j&1):
            b[i]|=1<<j
            b[j]|=1<<i
    @lru_cache(None)
    def trim(vs):
        p=first_red_path(b,vs)
        if not p: return vs[:23]
        if len(vs)==23: return None
        for x in p:
            sol=trim(tuple(y for y in vs if y!=x))
            if sol is not None: return sol
    vs=trim(tuple(range(27)))
    if vs is not None:
        print("K27 seed: deleted",sorted(set(range(27))-set(vs)),flush=True)
        return b,vs

    mask20=int("6b4d1e1a1f07f2fd4fd07fa12fffff825ff92ffc7ff00",16)
    seed=[0]*20
    for k,(i,j) in enumerate(combinations(range(20),2)):
        if mask20>>k&1: seed[i]|=1<<j;seed[j]|=1<<i
    vs=tuple(range(23))
    for extra in combinations_with_replacement(range(20),3):
        labels=[i for i in range(20) for _ in range(1+extra.count(i))]
        b=[sum((seed[i]>>j&1)<<t for t,j in enumerate(labels)) for i in labels]
        if not first_red_path(b,vs):
            print("K20 seed: extra copies",extra,flush=True)
            return b,vs

    # No seed restrictions on the fallback search.
    edges=list(combinations(vs,2))
    E={e:k for k,e in enumerate(edges,1)}
    F=CNF(from_clauses=[[-E[i,j],-E[j,k],-E[k,l],-E[i,l]]
                        for i,j,k,l in combinations(vs,4)])
    T={}
    for d in range(1,23):
        for i in range(23-d):
            j=i+d
            for s in (0,1):
                carry=(i,j-1) if s==0 else (i+1,j)
                inner=(i+1,j) if s==0 else (i,j-1)
                for h in range(2,min(7,d+1)+1):
                    t=T[s,i,j,h]=F.nv+1
                    if h<=d: F.append([-T[s,*carry,h],t])
                    if h==2: F.append([E[i,j],t])
                    else:
                        F.append([E[i,j],-T[1-s,*inner,h-1],t])
                        F.append([-t,T[s,i,j,h-1]])
                if d>=7: F.append([E[i,j],-T[1-s,*inner,7]])
    with Cadical195(bootstrap_with=F.clauses) as solver:
        solver.conf_budget(3000000)
        res=solver.solve_limited()
        print("K23 unrestricted status",res,flush=True)
        if res is not True: return None
        pos=set(solver.get_model())
    b=[0]*23
    for i,j in edges:
        if E[i,j] in pos: b[i]|=1<<j;b[j]|=1<<i
    return b,vs

sol=find()
if sol is not None: certify(*sol)
```

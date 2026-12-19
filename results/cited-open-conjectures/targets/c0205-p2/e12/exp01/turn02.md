```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def unions_of(rows):
    out = [0] * (1 << len(rows))
    for t in range(1, len(out)):
        b = t & -t
        out[t] = out[t ^ b] | rows[b.bit_length()-1]
    return out

# Rebuild the previous enumeration if runs have independent namespaces.
def rebuild():
    types, seen = [[], []], set()
    for n in range(1, 12):
        gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
        for g in gs:
            c = nx.bipartite.color(g)
            for s in (0, 1):
                X = [v for v in g if c[v] == s]
                Y = [v for v in g if c[v] != s]
                if len(X) > 7 or len(Y) > 8:
                    continue
                E = [(i,j) for i,x in enumerate(X) for j,y in enumerate(Y) if y in g[x]]
                for mark in [None] + X:
                    m = int(mark is not None)
                    if any(g.degree(v) >= 5 + int(v == mark) for v in g):
                        continue
                    waste = {v: (10-int(v==mark) if g.degree(v)==0 else
                                 2-int(v==mark) if g.degree(v)==1 else 0) for v in g}
                    slack = 11-n-m-sum(waste.values())
                    if slack < 0:
                        continue
                    def root(v,p):
                        return (2 if v==mark else int(v in X),
                                tuple(sorted(root(w,v) for w in g[v] if w!=p)))
                    key = min(root(v,-1) for v in nx.center(g))
                    if key in seen:
                        continue
                    seen.add(key)
                    intervals = []
                    for i,j in E:
                        x,y = X[i],Y[j]
                        side, todo = {x}, [x]
                        while todo:
                            v = todo.pop()
                            for w in g[v]:
                                if w not in side and (v,w)!=(x,y):
                                    side.add(w)
                                    todo.append(w)
                        lo = 1+len(side)+int(mark in side)+sum(waste[v] for v in side)
                        intervals.append((lo,lo+slack))
                    types[m].append((len(X),len(Y),E,intervals,X.index(mark) if m else -1))
    out = []
    for T in types[1]:
        for U,V in combinations_with_replacement(types[0],2):
            if tuple(sum(c[t] for c in (T,U,V)) for t in (0,1)) != (7,8):
                continue
            r=s=0
            E,iv=[],[]
            for a,b,ee,ii,_ in (T,U,V):
                E.extend((r+x,s+y) for x,y in ee)
                iv.extend(ii)
                r+=a
                s+=b
            H=[0]*7
            HT=[0]*8
            for x,y in E:
                H[x] |= 1<<y
                HT[y] |= 1<<x
            mark=T[4]
            out.append((E,iv,H,HT,[5+int(i==mark)-d.bit_count() for i,d in enumerate(H)],
                        [5-d.bit_count() for d in HT],mark))
    return out

if "forests" not in globals():
    forests = rebuild()
assert len(forests) == 73

@lru_cache(None)
def margin_fit(D,O,J,K):
    # Gale cut inequalities with a forbidden D-by-J rectangle.
    return all(sum(D[:a])+sum(O[:b]) <=
               sum(min(b,z) for z in J)+sum(min(a+b,z) for z in K)
               for a in range(len(D)+1) for b in range(len(O)+1))

def split(ds,M):
    return tuple(tuple(sorted((d for t,d in enumerate(ds) if (M>>t&1)==v),
                              reverse=True)) for v in (1,0))

def low_split(n,i,h):
    return ((4,)*(i-h)+(3,)*h, (4,)*(n-4-i+h)+(3,)*(4-h))

def solve_pair(f):
    E,interval,H,HT,dr,dc,mark = forests[f]
    rn,cn = unions_of(H),unions_of(HT)
    pool=IDPool()
    fresh=pool.id
    clauses=[]
    def exact(v,k):
        clauses.extend(CardEnc.equals(lits=v,bound=k,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    def block(n,d,heavy):
        # Rows indexed by high copies, columns by opposite low copies.
        M=[[fresh() for _ in range(n)] for _ in range(n)]
        MT=list(map(list,zip(*M)))
        low=[3]*4+[4]*(n-4)
        for v,k in zip(M,d):
            exact(v,k)
        for v,k in zip(MT,low):
            exact(v,k)
        # Hall for a mixed perfect matching, and strong-3 expansion for
        # every pure high/low subset. These clauses also force tightness
        # of both low neighborhoods whenever equality is needed.
        for mat,ds,other in ((M,d,unions_of(heavy)),(MT,low,None)):
            for t in range(1,1<<n):
                outside=(other[t] if other is not None else (t&15)).bit_count()
                need=max(t.bit_count(),t.bit_count()+3-outside)
                vs=list(ids(t))
                if need<=max(ds[u] for u in vs):
                    continue
                if need>n:
                    clauses.append([])
                    continue
                for holes in combinations(range(n),n-need+1):
                    clauses.append([mat[u][v] for u in vs for v in holes])
        return M

    P=block(7,dr,H)
    Q=block(8,dc,HT)
    left,right=[],[]
    sizes=[]
    for e,((x,y),(lo,hi)) in enumerate(zip(E,interval)):
        L=[fresh() for _ in range(15)]  # high rows, then low rows
        W=[fresh() for _ in range(15)]  # high columns, then low columns
        left.append(L)
        right.append(W)
        I,J=L[7:],W[8:]
        for t in range(7):
            for q in range(7):
                clauses.append([-L[t],-J[q],-P[t][q]])
        for t in range(8):
            for q in range(8):
                clauses.append([-W[t],-I[q],-Q[t][q]])
        for t in range(4):
            clauses.append([-I[t],-J[t]])

        # An option fixes high masks A,B and the low-shore sizes, split
        # into active matching endpoints and isolated low copies.
        # With both low shores nonempty, the four matching edges must
        # each select exactly one endpoint. No ordering of isolates is fixed.
        groups=[I[:4],I[4:],J[:4],J[4:]]
        countgate={}
        def gate(g,k):
            if (g,k) not in countgate:
                v=fresh()
                countgate[g,k]=v
                b=groups[g]
                for t in combinations(b,k+1):
                    clauses.append([-v]+[-w for w in t])
                for t in combinations(b,len(b)-k+1):
                    clauses.append([-v]+list(t))
            return countgate[g,k]
        options=[]
        for A in range(1,128):
            if (A & HT[y]) != 1<<x:
                continue
            a=A.bit_count()
            free=255^rn[A]
            sub=free
            while True:
                B=sub | (1<<y)
                b=B.bit_count()
                for u in range(3):
                    j,i=7-a-u,8-b-(2-u)
                    if min(i,j)<0 or not lo<=a+i<=hi:
                        continue
                    if i==0 and sub!=free or j==0 and A!=((127^cn[B])|(1<<x)):
                        continue
                    for il in range(max(0,i-4),min(i,4)+1):
                        for jl in range(max(0,j-3),min(j,4)+1):
                            if il+jl>4:
                                continue
                            ni,nj=8-b+il,7-a+jl
                            if i and ni<i+3 or j and nj<j+3:
                                continue
                            if i and j and (il+jl!=4 or ni!=i+3 or nj!=j+3):
                                continue
                            if not margin_fit(*split(dr,A),*low_split(7,j,jl)):
                                continue
                            if not margin_fit(*split(dc,B),*low_split(8,i,il)):
                                continue
                            v=fresh()
                            options.append(v)
                            for t in range(7):
                                clauses.append([-v,L[t] if A>>t&1 else -L[t]])
                            for t in range(8):
                                clauses.append([-v,W[t] if B>>t&1 else -W[t]])
                            for g,k in enumerate((il,i-il,jl,j-jl)):
                                clauses.append([-v,gate(g,k)])
                if sub==0:
                    break
                sub=(sub-1)&free
        sizes.append(len(options))
        clauses.append(options)
    # Opposite shores at a common endpoint are disjoint, now including
    # their actual low-copy labels, not just their sizes.
    for e,(x,y) in enumerate(E):
        for d,(xx,yy) in enumerate(E[:e]):
            for same,U in ((x==xx,right),(y==yy,left)):
                if same:
                    clauses.extend([[-a,-b] for a,b in zip(U[e],U[d])])
    print("forest",f,"mark",mark,"edges",E,"option counts",sizes,
          "vars",pool.top,"clauses",len(clauses),flush=True)

    def decode(M,on):
        return [sum(1<<j for j,v in enumerate(row) if v in on) for row in M]

    # Search for a *common* pair of blocks. Remaining mixed-subset
    # connectivity constraints are separated exactly from integral models.
    rejected=0
    with Solver(name="cadical195",bootstrap_with=clauses) as sat:
        while sat.solve():
            on={v for v in sat.get_model() if v>0}
            p,q=decode(P,on),decode(Q,on)
            qt=[sum(1<<y for y in range(8) if q[y]>>t&1) for t in range(8)]
            rows=[h|(z<<8) for h,z in zip(H,p)]+[
                qt[t] | ((1<<(8+t)) if t<4 else 0) for t in range(8)]
            ns=unions_of(rows)
            bad=0
            for A in range(1,1<<15):
                a=A.bit_count()
                if a>12 or ns[A].bit_count()>=a+3:
                    continue
                holes=32767^ns[A]
                # This empty rectangle has total size >=13. Every
                # strongly 3-connected completion must put an entry in it.
                clause=[]
                for t in ids(A):
                    if t<7:
                        clause.extend(P[t][j] for j in ids(holes>>8))
                    else:
                        clause.extend(Q[y][t-7] for y in ids(holes&255))
                assert not any(v in on for v in clause)
                sat.add_clause(clause)
                bad+=1
                if bad==32:
                    break
            if bad:
                rejected+=1
                continue
            rectangles=[]
            for e,(x,y) in enumerate(E):
                a=sum(1<<i for i,v in enumerate(left[e]) if v in on)
                b=sum(1<<i for i,v in enumerate(right[e]) if v in on)
                assert a.bit_count()+b.bit_count()==13
                assert [(i,j) for i in ids(a) for j in ids(rows[i]&b)]==[(x,y)]
                rectangles.append((a,b))
            print("EXPANSION-VALID PAIR",f,"P",p,"Q",q,
                  "rectangles",rectangles,"rejected before it",rejected,flush=True)
            return f,E,rows,p,q,rectangles
    print("UNSAT",f,"expansion-invalid models separated",rejected,flush=True)

pairs=[z for f in (11,35) if (z:=solve_pair(f)) is not None]
print("Forests with a jointly realizable twelve-edge mask:",[z[0] for z in pairs])
```

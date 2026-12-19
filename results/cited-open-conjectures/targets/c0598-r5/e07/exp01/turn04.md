```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict
import numpy as np
from pysat.solvers import Solver

# Real graphs printed by the preceding search, not unions of compatible types.
rows = {
    0: (394254,296973,4395,91127,7720,441436,81064,177480,474764,177432,113649,210290,520180,172008,4104,79522,171336,80801,4387),
    1: (526350,561165,336891,182231,867884,535636,866476,539980,802444,533788,15288,894449,9682,1040372,532488,534538,10324,532488,10580,191475),
    2: (1839118,1056781,673787,364519,1996324,1840220,1713324,1865036,1847948,1316124,1932028,29704,1044401,2088402,2079892,28680,29704,1863764,161721,1209845,681971),
    3: (1581070,2506765,298875,597991,17956,4088924,4089004,1582408,3565196,4089116,4125708,4125708,0),
    4: (7356430,294925,729083,277511,280100,279636,279716,279876,280196,279828,8309756,8311820,8382476,118792,114673,97282,8318980,72708,73722,72708,72705,72705,72705)
}
rows[3] = (1581070,2506765,298875,597991,17956,4088924,4089004,1582408,3565196,4089116,4124124,4125708,59400,122849,1916786,4144132,57352,36706,53094,52969,53217,36706)
rows[3] = rows[3][:10] + (4125708-64,) + rows[3][11:] if False else (
    1581070,2506765,298875,597991,17956,4088924,4089004,1582408,3565196,4089116,4124124,4125708,59400,122849,1916786,4144132,57352,36706,53094,52969,53217,36706)
# Reconstruct the one transcribed row from all its opposite incidences.
rows[3] = rows[3][:10]+(sum(((m>>10)&1)<<i for i,m in enumerate(rows[3]) if i!=10),)+rows[3][11:]

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

p5=list(combinations(range(5),2))
forbid=defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    forbid[sum((e in E)<<j for j,e in enumerate(p5))].add(
        sum(((i,5) in E)<<i for i in range(5)))

def audit(d,G):
    n=len(G)
    full=(1<<n)-1
    assert all(not (m>>n or m>>i&1) and all(G[j]>>i&1 for j in bits(m))
               for i,m in enumerate(G))
    N=[m|1<<i for i,m in enumerate(G)]
    assert all(m&15 for m in N)
    def reach(m):
        z=0
        for i in bits(m): z|=N[i]
        return z
    comp=1
    while reach(comp)!=comp: comp=reach(comp)
    assert comp==full
    def paths(last,rem,k):
        nxt=G[last]&rem
        if k==5: return nxt.bit_count()
        return sum(paths(j,rem&~G[last],k+1) for j in bits(nxt))
    p6=sum(paths(i,full^(1<<i),1) for i in range(n))//2
    assert p6==0
    k=10+d
    root=k-1 if d else 4
    priv=[k,k+1,k+2,root]
    assert all(G[r]&15==1<<i for i,r in enumerate(priv))
    gamma=next(g for g in range(1,5) if any(reach(sum(1<<i for i in c))==full
                     for c in combinations(range(n),g)))

    lut=[np.array([reach(m<<s & full) for m in range(256)],dtype=np.uint32)
         for s in range(0,n,8)]
    def game(t,anchors=()):
        shape=(n,)*t
        ix=np.indices(shape)
        allowed=np.ones(shape,dtype=bool)
        for a in anchors: allowed &= (ix==a).any(axis=0)
        cover=np.zeros(shape,dtype=np.uint32)
        for ar in ix: cover|=np.asarray(N,dtype=np.uint32)[ar]
        T=np.where(allowed,np.uint32(full)^cover,np.uint32(0))
        canon=tuple(zip(*combinations_with_replacement(range(n),t)))
        rounds=[]
        root_death=None
        while True:
            rounds.append(sum(int(x).bit_count() for x in T[canon]))
            if t==3 and root_death is None and not (int(T[0,0,1])>>root&1):
                root_death=len(rounds)-1
            R=np.zeros(shape,dtype=np.uint32)
            for j,L in enumerate(lut): R|=L[(T>>(8*j))&255]
            R[~allowed]=full
            # Intersect over the simultaneous Cartesian product of cop moves.
            for axis in range(t):
                Y=np.moveaxis(R,axis,0)
                V=np.stack([np.bitwise_and.reduce(Y[list(bits(B))],axis=0) for B in N])
                R=np.moveaxis(V,0,axis)
            U=T&R
            if np.array_equal(U,T): break
            T=U
        return rounds,int(np.count_nonzero(T[canon])),root_death
    games=[game(t)[:2] for t in (1,2,3)]
    anchored = {}
    for a,b in combinations(range(4),2):
        history,openings,death=game(3,(a,b))
        anchored[a,b]=(history[-1],openings,death if (a,b)==(0,1) else '-')
    print("d",d,"n",n,"edges",sum(map(int.bit_count,G))//2,"P6",p6,
          "gamma",gamma,"unrestricted (state hist, nonempty openings)",games,
          "keeping each Q pair occupied (fixed states, nonempty openings, marked root death)",
          anchored,flush=True)

    # Forbid exactly the neighborhoods of one fresh vertex that create a P6.
    # This tests a cop move against ALL one-vertex extensions, not just the
    # actual graph. Absence of both named and fresh replies eliminates a
    # required state in every P6-free completion dominated by the same Q.
    cnf=[[1,2,3,4]]
    for s in combinations(range(n),5):
        c=sum(((G[s[i]]>>s[j])&1)<<l for l,(i,j) in enumerate(p5))
        for m in forbid.get(c,()):
            cnf.append([(-1 if m>>j&1 else 1)*(x+1) for j,x in enumerate(s)])
    states=[((0,0,1),root)]+[(tuple(j for j in range(4) if j!=i),r)
                               for i,r in enumerate(priv)]
    with Solver(name='g4',bootstrap_with=cnf) as S:
        for C,r in states:
            moves=sorted({tuple(sorted(x)) for x in product(*(bits(N[i]) for i in C))})
            kills=[]
            fresh_only=0
            example=None
            for D in moves:
                named=N[r]&~(N[D[0]]|N[D[1]]|N[D[2]])
                if named: continue
                ass=[r+1]+[-(j+1) for j in set(D)]
                if not S.solve(assumptions=ass):
                    kills.append(D)
                else:
                    fresh_only+=1
                    if example is None:
                        qm=[m for m in range(1,16) if S.solve(assumptions=ass+
                            [(i+1 if m>>i&1 else -(i+1)) for i in range(4)])]
                        example=(D,qm)
            print("  required",C,r,"moves",len(moves),"need fresh",fresh_only,
                  "no possible reply",len(kills),"first kill",next(iter(kills),None),
                  "first fresh-only (move, possible Q masks)",example,flush=True)

for d,G in sorted(rows.items()):
    audit(d,G)
```

```python
from itertools import combinations, combinations_with_replacement, product
from pysat.solvers import Solver

# A neutral pair cannot survive minimality. Verify the local color identities
# used in the proof, and explicitly merge the only remaining periodic words.
colors = range(5)
def covered(p,c,r,u,d,v):
    return c==d or r==u or p==v

# If p=r, a vertex of color p on the other cycle cannot be covered.
# If p is absent over there, coverage forces every vertex there to have
# color c, which also cannot form a cycle.
for p,c,u,v in product(colors,repeat=4):
    if p!=c and u!=p and v!=p:
        assert not covered(p,c,p,u,p,v)
# Thus every consecutive triple on either cycle is rainbow. For each
# rainbow triple (p,c,r), summing coverage over the opposite cycle gives
# |B| <= mult_B(p)+mult_B(c)+mult_B(r) <= |B|. Hence both cycles use
# precisely the same three colors and both repeat a permutation of them.
for sign in (1,-1):
    ok=all(covered((i-1)%3,i,(i+1)%3,(j-sign)%3,j,(j+sign)%3)
           for i,j in product(range(3),repeat=2))
    assert ok == (sign==1)
neutral=0
for P in range(3,41,3):
    for Q in range(P,41-P,3):
        segs={}
        for tag,L in enumerate((P,Q)):
            segs[tag,0]=[(tag,0)]
            segs[tag,1]=[(tag,1)]
            segs[tag,2]=[(tag,i) for i in range(2,L)]
        H=sum((segs[z] for z in [(0,0),(1,2),(0,1),(1,0),(0,2),(1,1)]),[])
        assert len(set(H))==P+Q
        for (t,i),(u,j) in zip(H,H[1:]+H[:1]):
            if t==u:
                assert j==(i+1)%(P,Q)[t]
            else:
                # The reverse arc is incompatible: its successor and
                # predecessor would have different colors.
                assert i%3!=j%3 and (j+1)%3!=(i-1)%3
        neutral+=1
print("neutral-pair periodic length types explicitly merged:",neutral,flush=True)

# For an ordered cyclic triangle of pairs A->B->C->A, test only color
# constraints needed by one three-cut Hamilton exchange. A missing forward
# link x -> succ(y) requires color(x)=color(succ(y)) or
# color(pred(x))=color(succ^2(y)). Windows, rather than full cycles, make
# UNSAT apply simultaneously to all larger lengths.
def triple(lengths,W):
    # 0 denotes an open window with W eligible tails. A positive entry is
    # a whole cycle; it has exactly that many eligible tails.
    n=0; C=[]; tails=[]; s=Solver(name="cadical195")
    def fresh():
        nonlocal n
        n+=1
        return n
    for L in lengths:
        N=L or W+3
        word=[tuple(fresh() for _ in colors) for i in range(N)]
        C.append(word)
        tails.append(range(L) if L else range(1,W+1))
        for i,row in enumerate(word):
            s.add_clause(row)
            for x,y in combinations(row,2): s.add_clause([-x,-y])
            if i or L:
                for x,y in zip(row,word[i-1]): s.add_clause([-x,-y])
    s.add_clause([C[0][0][0]])
    s.add_clause([C[0][1][1]])
    eq={}
    def equal(X,Y):
        key=tuple(sorted((X[0],Y[0])))
        if key not in eq:
            z=eq[key]=fresh()
            for a,b in zip(X,Y):
                s.add_clause([-a,-b,z]); s.add_clause([-a,b,-z])
        return eq[key]
    F={}
    for t,X in enumerate(C):
        u=(t+1)%3; Y=C[u]
        for i,j in product(tails[t],tails[u]):
            a=equal(X[i],Y[(j+1)%len(Y)])
            b=equal(X[(i-1)%len(X)],Y[(j+2)%len(Y)])
            z=F[t,i,j]=fresh()
            s.add_clause([a,b,z])
    for i,j,k in product(*tails):
        s.add_clause([-F[0,i,j],-F[1,j,k],-F[2,k,i]])
    s.conf_budget(180000)
    res=s.solve_limited()
    witness=None
    if res:
        M=set(s.get_model())
        witness=[''.join(str(next(i for i,v in enumerate(row) if v in M))
                         for row in X) for X in C]
    s.delete()
    return res,witness
for W in (3,4,5,6,8):
    for ls in ((0,0,0),(3,0,0),(3,3,0),(3,3,3),(4,0,0)):
        res,example=triple(ls,W)
        print("three-cut window",W,ls,"SAT/UNSAT/unknown",res,example,flush=True)
```

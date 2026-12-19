```python
from itertools import combinations, permutations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Independently verify the lower witness, then recheck the upper-bound
# premises with a different AP encoding and a second solver used only
# for unit propagation. No earlier pair-state tables are loaded.
def counts(n, red):
    nr = nb = total = 0
    for a,b,c,d,e,f in combinations(range(n),6):
        total += 1
        nr += all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        nb += all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    return total,nr,nb

flips = {1:(25,26), 2:(7,8), 3:(8,), 4:(6,7,8,25,26),
         5:(6,7,8,9,25,26), 21:(25,27), 22:(25,26,27), 23:(25,26)}
red = {(i,j) for i,j in combinations(range(27),2) if j-i>=5}
red.symmetric_difference_update((i-1,j-1) for i,js in flips.items() for j in js)
cert = counts(27,red)
assert cert == (296010,0,0)
print("lower witness: red edges, subsets/MC6/AP6",len(red),cert,flush=True)

def build(lens,h=None,star=False):
    n=sum(lens)
    V=range(n)
    chains=[list(range(sum(lens[:k]),sum(lens[:k+1]))) for k in range(len(lens))]
    cr={v:(k,r) for k,ch in enumerate(chains) for r,v in enumerate(ch,1)}
    cnf=[]
    add=cnf.append
    top=0
    def var():
        nonlocal top
        top+=1
        return top
    O,E,D,B,P,T,S2,S3,S4=({} for _ in range(9))
    for i,j in combinations(V,2):
        o=var()
        O[i,j],O[j,i]=o,-o
        e=E[i,j]=E[j,i]=var()
        if cr[i][0]==cr[j][0]: add([o])
        for a,b in ((i,j),(j,i)):
            for tab,colour in ((D,e),(B,-e)):
                v=tab[a,b]=var()
                add([-v,O[a,b]]); add([-v,colour]); add([v,-O[a,b],-colour])
            for tab in (P,T,S2,S3,S4):
                tab[a,b]=var()
            k,r=cr[a]
            l,t=cr[b]
            cap=7 if star and (k==0 or l==0) else h
            if cap is not None and r+1+lens[l]-t>cap:
                add([-D[a,b]])
    for i,j,k in combinations(V,3):
        add([-O[i,j],-O[j,k],O[i,k]])
        add([O[i,j],O[j,k],-O[i,k]])
    for k,ch in enumerate(chains):
        for i,j in zip(ch,ch[1:]): add([E[i,j]])
        for i,j in zip(ch,ch[5:]): add([-E[i,j]])
        if k and lens[k]==lens[k-1] and (not star or k==2):
            add([O[chains[k-1][0],ch[0]]])
    if h is not None:
        ht={(i,t):var() for i in V for t in range(2,h+1)}
        for i in V:
            k,r=cr[i]
            for t in range(2,h+1):
                if t<=r: add([ht[i,t]])
                if t>h-lens[k]+r: add([-ht[i,t]])
                if t>2: add([-ht[i,t],ht[i,t-1]])
        for i,j in permutations(V,2):
            add([-D[i,j],ht[j,2]])
            add([-D[i,j],-ht[i,h]])
            for t in range(2,h): add([-D[i,j],-ht[i,t],ht[j,t+1]])

    # S2,S3,S4 certify successive edges in the blue walk
    # a-f-b-e-c-d. They extend inwards: column, row, column, row.
    for i,j,k in permutations(V,3):
        add([-D[i,j],-D[j,k],P[i,k]])
        add([-P[i,j],-D[j,k],T[i,k]])
        add([-P[i,j],-T[j,k],-E[i,k]])
        add([-O[i,j],-B[i,k],-B[j,k],S2[j,k]])
        add([-O[j,k],-S2[i,k],-B[i,j],S3[i,j]])
        add([-O[i,j],-S3[i,k],-B[j,k],S4[j,k]])
        add([-O[j,k],-S4[i,k],-B[i,j]])
    return cnf

def check_rup(cnf,proof,deadline):
    # Ignoring deletions is sound for RUP. A contradiction at level
    # zero during input/lemma insertion is itself a finished proof.
    with Solver(name="m22") as checker:
        for c in cnf:
            if not checker.add_clause(c,no_return=False):
                return ("input-UP",0)
        checked=0
        for line in (*proof,"0"):
            if line.startswith("d"): continue
            if checked%128==0 and monotonic()>deadline:
                return ("unfinished",checked)
            ints=list(map(int,line.split()))
            assert ints[-1]==0
            c=ints[:-1]
            ok,_=checker.propagate(assumptions=[-x for x in c])
            assert not ok, ("not RUP",checked,c)
            checked+=1
            if not c or not checker.add_clause(c,no_return=False):
                return ("verified",checked)
    raise AssertionError("no contradiction")

start=monotonic()
for lens,h,star in [((11,),None,False),((10,6),10,False),((9,7),10,False),
                    ((8,8),10,False),((7,7,6),7,False),((7,7,7),8,True)]:
    cnf=build(lens,h,star)
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        budget=min(50,max(.1,260+start-monotonic()))
        timer=Timer(budget,s.interrupt)
        timer.daemon=True
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join(); s.clear_interrupt()
        if ans is False:
            proof=s.get_proof() or []
            status=check_rup(cnf,proof,min(start+267,monotonic()+42))
            digest=sha256("\n".join(proof).encode()).hexdigest()[:20]
            print(lens,"cap",h,"star",star,"UNSAT; clauses/proof lines",
                  len(cnf),len(proof),"RUP",status,"proof hash",digest,flush=True)
        else:
            print(lens,"cap",h,"star",star,"result",ans,flush=True)
    if monotonic()>start+260: break
```

```python
from itertools import combinations, permutations
from base64 import b85decode
from zlib import decompress
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Keep interleavings symbolic: the objects are named by chain and rank,
# and comparisons between different chains are SAT variables.
states77 = "c-qxdK?1`d2qXXh^tL)6L|Scc_0S3?L<G!Uwb1Q;>-)VOtMCqE1cv>+NC;dJg|-yN%88)}<PK*UK}`qsJQN57(#XNn!$vAv3L=J9Jgh>7kJSAwF{>bVgtL0#BFAAS+9cHKp4YQMQWu3uyWQv<X5tM4-f<Af1G)8ZxD>L86rB3z@MS&C?aS%Ni=$3g^a)CJbL5EjsG4$|Lz9gwSHFg+uL(enSX(mx;p0sFDTPK5nnW=d`9sFnq!OWsmbN2g656b`u$K`XC(iZk10>P``2"
states78 = "c-pm8(Gr6&2qXXh(>rGy5}>-5d1s{vq(ErIe;));CH@1~Yti3JiSN5yeQOf%5RBVp9o>&Rw?dj+pA}8u0zIpm|BLd@V#U8Dhd2iVYdZURXcUtH4w>_NDkzdT!s@Br5v8MN6B-Iq61(sN8=Qt|ZVhO})x`D!VezDV<e7$qmk&JL>Pz>7l99$%@>b7NLXKV!!$S%6k)6A>#f06o=|G<j?`FbpI&vn#@vi-q`r8e_z{hUZi%0m;h9v47olOQ^4d6s{O6FH?FsU9kC%Oq858IdgQN}m26VekXCt~Evk8mZiBs+#kWYqxk0V$9IYy"
states76 = "c-rNY(F(vI2t|+o|I-^o$jGsDLQv-+NYu;K0!40~qu~eTlXRUFz+&~1F5wi^`Vrp6_r6rUuug**jJ@&deF1(?L3PbUNX(0=luow7KxUg(J<|HUt_9iB(R5FG#@8C-0<4Dx-~"

def build(z):
    lens = (7,7,z)
    h = 7 if z==6 else 8
    n = sum(lens)
    V = range(n)
    chains = [list(range(sum(lens[:k]),sum(lens[:k+1]))) for k in range(3)]
    cr = {v:(k,r) for k,ch in enumerate(chains) for r,v in enumerate(ch,1)}
    s = Solver(name="g4")
    add = s.add_clause
    top = 0
    def var():
        nonlocal top
        top += 1
        return top

    O,R,D,B,P,T,C,F,U,W = ({} for _ in range(10))
    for i,j in combinations(V,2):
        o=var()
        O[i,j],O[j,i]=o,-o
        red=var()
        R[i,j]=R[j,i]=red
        for a,b in ((i,j),(j,i)):
            d,bl=var(),var()
            D[a,b],B[a,b]=d,bl
            for v,colour in ((d,red),(bl,-red)):
                add([-v,O[a,b]])
                add([-v,colour])
                add([-O[a,b],-colour,v])
            for tab in (P,T,C,F,U,W):
                tab[a,b]=var()
            k,r=cr[a]
            l,t=cr[b]
            cap = 7 if z==6 or k==0 or l==0 else 8
            if r>=cap-lens[l]+t:
                add([-d])
        if cr[i][0]==cr[j][0]:
            add([o])
    for ch in chains:
        for i,j in zip(ch,ch[1:]): add([R[i,j]])
        for i,j in zip(ch,ch[5:]): add([-R[i,j]])
    for i,j,k in combinations(V,3):
        add([-O[i,j],-O[j,k],O[i,k]])
        add([O[i,j],O[j,k],-O[i,k]])

    height = {(i,t):var() for i in V for t in range(2,h+1)}
    for i in V:
        k,r=cr[i]
        for t in range(2,h+1):
            if t<=r: add([height[i,t]])
            if t>h-lens[k]+r: add([-height[i,t]])
            if t>2: add([-height[i,t],height[i,t-1]])
    for i,j in permutations(V,2):
        d=D[i,j]
        add([-d,height[j,2]])
        add([-d,-height[i,h]])
        for t in range(2,h):
            add([-d,-height[i,t],height[j,t+1]])

    # P,T are endpoints of increasing red paths of 2,3 edges.
    # C[b,f] witnesses blue af,bf for a<b<f.
    # F[c,e] witnesses blue cd,ce for c<d<e.
    # U[b,e] and W[b,e] extend these arms to the middle blue edge be.
    for i,j,k in permutations(V,3):
        add([-D[i,j],-D[j,k],P[i,k]])
        add([-P[i,j],-D[j,k],T[i,k]])
        add([-P[i,j],-T[j,k],-R[i,k]])
        add([-O[i,j],-B[i,k],-B[j,k],C[j,k]])
        add([-O[j,k],-B[i,j],-B[i,k],F[i,k]])
        add([-C[i,k],-O[j,k],U[i,j]])
        add([-F[j,k],-O[i,j],W[i,k]])
    for i,j in permutations(V,2):
        add([-U[i,j],-B[i,j],-W[i,j]])

    allowedAB=[]
    for k,l in combinations(range(3),2):
        A,Bch=chains[k],chains[l]
        p,q=len(A),len(Bch)
        data = states76 if q==6 else states78 if (z==7 and k==1) else states77
        state=iter(decompress(b85decode(data)))
        for aa in combinations(range(p+q),p):
            if p==q and aa[0]!=0: continue
            ok=next(state)
            assert ok in (0,1)
            for slots in ([set(aa),set(range(p+q))-set(aa)] if p==q else [set(aa)]):
                ia,ib=iter(A),iter(Bch)
                w=[next(ia) if t in slots else next(ib) for t in range(p+q)]
                cross=[O[a,b] for a,b in zip(w,w[1:]) if cr[a][0]!=cr[b][0]]
                if not ok:
                    add([-v for v in cross])
                elif (k,l)==(0,1):
                    if z!=6 or w[0]==A[0]:
                        allowedAB.append(cross)
        assert next(state,None) is None
    if z==6:
        add([O[chains[0][0],chains[1][0]]])
    else:
        # B and C are interchangeable, A is the centre of the unmarked star.
        add([O[chains[1][0],chains[2][0]]])
    return s,O,R,allowedAB

def solve(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.daemon=True
    timer.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def witness(s,O,R,z):
    n=14+z
    M=set(s.get_model())
    order=sorted(range(n),key=lambda j:sum(O[i,j] in M for i in range(n) if i!=j))
    assert all(O[i,j] in M for i,j in combinations(order,2))
    edges={(a,b) for a,b in combinations(range(n),2) if R[order[a],order[b]] in M}
    nr=nb=0
    for a,b,c,d,e,f in combinations(range(n),6):
        nr+=all(x in edges for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        nb+=all(x not in edges for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    assert nr==nb==0
    print("verified projection",order,"MC6/AP6",nr,nb,"red rows",
          [format(sum(1<<(j-i-1) for j in range(i+1,n) if (i,j) in edges),"x")
           for i in range(n-1)],flush=True)

for z in (6,7):
    start=monotonic()
    s,O,R,cases=build(z)
    root=solve(s,[],18)
    print("symbolic triple", (7,7,z),"root",root,"AB strata",len(cases),flush=True)
    if root is True:
        witness(s,O,R,z)
    elif root is None:
        bad=unknown=0
        cores=[]
        # Short conflicting subsets of AB comparisons often eliminate many strata.
        for ass in sorted(cases,key=len):
            if any(c.issubset(ass) for c in cores):
                bad+=1
                continue
            if monotonic()-start>132:
                break
            ans=solve(s,ass,min(1.5,max(.05,133+start-monotonic())))
            if ans is True:
                witness(s,O,R,z)
                break
            if ans is False:
                core=frozenset(s.get_core() or [])
                cores.append(core)
                s.add_clause([-x for x in core])
                bad+=1
            else:
                unknown+=1
        ruled=sum(any(c.issubset(ass) for c in cores) for ass in cases)
        print("AB strata certified excluded",ruled,"of",len(cases),"cores",len(cores),
              "interrupted calls",unknown,flush=True)
    s.delete()
```

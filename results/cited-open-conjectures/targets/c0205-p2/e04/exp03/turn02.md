```python
from itertools import combinations, permutations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Work with B = I + A(W), initially allowing its rows and columns to be
# relabeled independently. F are exit rows; E are entry columns.
# Let r,s count high rows/columns, a=|F_high|, b=|E_high|, p=r+s-m.
# The diagonal avoids low-low, hence has p high-high entries. If l counts
# low-low entries and h counts NONMATCHING high-high entries, degree sums give
# h >= max(r,s)+3*p+3+l-a-b. Every heavy witness is owned by a nonexit
# row or a nonentry column. By Lemma 2.1 ownership is injective, so
# h <= r+s-a-b. Thus min(r,s)>=3*p+3+l, impossible for p>=1, m<=10
# (min(r,s)<=floor((m+p)/2)). With p=0, W strong implies l>=1.
# At a high endpoint, each witness spends nonneighbors; for each heavy
# edge the two spends total m-4 in the interior matrix. Subtract these
# spends from the total high-endpoint internal nonneighbor count.
def cases(m):
    for r in range(1,m//2+1):
        s=m-r
        for l in range(1,r-2):
            for a in range(min(l,3)+1):
                for b in range(min(l,3)+1):
                    if r==s and a>b: continue
                    for h in range(s+3+l-a-b,min(m-a-b,m-1)+1):
                        slack=m*(m-4)+6-a-b+2*l-(m-2)*h
                        if slack>=0: yield r,s,l,a,b,h,slack

def patterns(r,s,l,a,b):
    # Low rows 0..s-1, low columns 0..r-1. Canonicalize the low-low
    # entries under permutations within each port class.
    x,y=3-a,3-b
    seen=set()
    for edges in combinations([(i,j) for i in range(s) for j in range(r)],l):
        if len({j for i,j in edges if i>=x})<a: continue
        if len({i for i,j in edges if j>=y})<b: continue
        keys=[]
        for perm in permutations(edges):
            R=[{},{}]; C=[{},{}]; t=[]
            for i,j in perm:
                g=int(i>=x); f=int(j>=y)
                ii=R[g].setdefault(i,(x if g else 0)+len(R[g]))
                jj=C[f].setdefault(j,(y if f else 0)+len(C[f]))
                t.append((ii,jj))
            keys.append(tuple(sorted(t)))
        seen.add(min(keys))
    return sorted(seen)

def solve(m,case,L,seconds):
    r,s,l,a,b,h,slack=case
    V=range(m)
    F=set(range(3-a)) | set(range(s,s+a))
    E=set(range(3-b)) | set(range(r,r+b))
    L=set(L)
    P=IDPool()
    z=P.id()
    cs=[[z]]
    def add(xs):
        xs=set(xs)
        if z in xs or any(-i in xs for i in xs): return
        cs.append(list(xs-{-z}))
    B=[[((z if (i,j) in L else -z) if i<s and j<r else P.id())
        for j in V] for i in V]
    BT=list(map(list,zip(*B)))
    def atleast(xs,n,guard=z):
        n-=xs.count(z)
        xs=[v for v in xs if abs(v)!=z]
        if n<=0: return
        if n>len(xs): add([-guard]); return
        for t in combinations(xs,len(xs)-n+1): add([-guard,*t])
    for xs in ([(B[i],4+(i>=s)-(i in F),i<s) for i in V]+
               [(BT[j],4+(j>=r)-(j in E),j<r) for j in V]):
        row,k,exact=xs
        atleast(row,k)
        if exact: atleast([-v for v in row],m-k)
    HH=[B[i][j] for i in range(s,m) for j in range(r,m)]
    cs.extend(CardEnc.equals(HH,h,vpool=P,encoding=EncType.seqcounter).clauses)

    # A perfect matching avoiding low-low and high-high recovers the
    # diagonal. Which such matching is chosen does not affect the fan tests.
    M={}
    for i in V:
        opts=range(r,m) if i<s else range(r)
        for j in opts:
            v=M[i,j]=P.id()
            add([-v,B[i][j]])
        add([M[i,j] for j in opts])
    for j in V:
        vs=[v for (i,t),v in M.items() if t==j]
        for u,v in combinations(vs,2): add([-u,-v])

    # Double lex is safe: maximize the row-major bit string over the
    # product of the remaining row and column permutation groups.
    def lex(x,y):
        eq=z
        for u,v in zip(x,y):
            if u==v: continue
            add([-eq,u,-v])
            nxt=P.id()
            add([-eq,-u,-v,nxt]); add([-eq,u,v,nxt])
            eq=nxt
    for A,low,ports in ((B,s,F),(BT,r,E)):
        groups={}
        for i in V:
            key=(i<low,i in ports,tuple(v==z for v in A[i]))
            if key in groups: lex(A[groups[key]],A[i])
            groups[key]=i

    witnesses={(i,j):[] for i in range(s,m) for j in range(r,m)}
    def fans(A,low,opp_low,ports,transpose):
        # For nonempty T of nonport rows, |N_B(T)|>=|T|+3.
        # A nonmatching heavy entry uv is essential to this test iff
        # some such T containing u is tight and v has no neighbor in T-u.
        core=sorted(set(V)-ports)
        union={0:[-z]*m}
        owners={}
        for i in core:
            if i>=low:
                own=[]
                for j in range(opp_low,m):
                    owners[i,j]=P.id()
                    own.append(owners[i,j])
                for x,y in combinations(own,2): add([-x,-y])
        for mask in range(1,1<<len(core)):
            bit=mask&-mask
            i=core[bit.bit_length()-1]
            prev=union[mask^bit]
            nb=[]
            for u,v in zip(prev,A[i]):
                if u==z or v==z: nb.append(z)
                elif u==-z or u==v: nb.append(v)
                elif v==-z: nb.append(u)
                else:
                    t=P.id()
                    add([-u,t]); add([-v,t]); add([-t,u,v])
                    nb.append(t)
            union[mask]=nb
            k=mask.bit_count()+3
            atleast(nb,k)
            if k<5: continue  # nonport heavy row has at least five entries
            tight=z if k==m else P.id()
            if k<m: atleast([-v for v in nb],m-k,tight)
            for ii,i in enumerate(core):
                if i<low or not (mask>>ii&1): continue
                prev=union[mask^(1<<ii)]
                for j in range(opp_low,m):
                    if prev[j]==z: continue
                    w=P.id()
                    add([-w,tight]); add([-w,-prev[j]])
                    add([-w,owners[i,j]])
                    key=(j,i) if transpose else (i,j)
                    witnesses[key].append(w)
    fans(B,s,r,F,False); fans(BT,r,s,E,True)
    for (i,j),ws in witnesses.items(): add([-B[i][j],*ws])

    with Glucose4(bootstrap_with=cs) as sol:
        timer=Timer(seconds,sol.interrupt); timer.daemon=True; timer.start()
        try:
            while True:
                ans=sol.solve_limited(expect_interrupt=True)
                if ans is not True: return ans
                truth={v for v in sol.get_model() if v>0}
                mate=[next(j for j in V if M.get((i,j),0) in truth) for i in V]
                rows=[sum(1<<j for j in V if i!=j and B[i][mate[j]] in truth)
                      for i in V]
                # W strong iff |N_B(T)|>|T| for each nonempty proper T.
                # If that fails, add the violated Hall cut independent of M.
                violation=False
                for mask in range(1,(1<<m)-1):
                    T=[i for i in V if mask>>i&1]
                    N={j for i in T for j in V if B[i][j] in truth}
                    if len(N)<=len(T):
                        sol.add_clause([B[i][j] for i in T for j in V if j not in N])
                        violation=True; break
                if not violation:
                    print("LOCAL MODEL: entry heads, exit tails, internal row masks",
                          [i for i in V if mate[i] in E],sorted(F),rows,flush=True)
                    return True
        finally:
            timer.cancel(); timer.join()

start=monotonic()
for m in (8,9,10):
    jobs=[(c,L) for c in cases(m) for L in patterns(*c[:5])]
    print("m",m,"cases",list(cases(m)),"low-block instances",len(jobs),flush=True)
    for c in cases(m):
        count=Counter(); unknown=[]
        for cc,L in jobs:
            if cc!=c: continue
            if monotonic()-start>273:
                count["not run"]+=1; continue
            ans=solve(m,c,L,8 if m<10 else 3)
            count[str(ans)]+=1
            if ans is None: unknown.append(L)
            if ans is True: raise SystemExit
        print("case",c,dict(count),"timeouts",unknown,flush=True)
```

```python
# Pinned test at every cardinality for H consisting of arbitrary four-sets
# and one exceptional upper member A. Use order-dependent downshift
# certificates, not a floating-point integer-programming verdict.
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

V=511
X=15
W=(252,224,189,144,84)
subs=lambda x: (t for t in range(512) if (t&x)==t)
high=[sum(1<<a for a in range(512) if a>>j&1) for j in range(9)]

def test(i,c):
    A=(1<<(4+i))-1
    B=(((1<<c)-1)<<4)|(((1<<(4-c))-1)<<(4+i))
    assert B<=511 and B.bit_count()==4 and not B&X and B&A!=B
    G=[z for z in (X,(A^X)&B,(A^X)&~B,B&~A,V&~(A|B)) if z]
    T=[tuple((x&g).bit_count() for g in G) for x in range(512)]
    reps={}
    for x,t in enumerate(T):reps.setdefault(t,x)
    mult=Counter(T)
    L=[a for a in range(512) if a.bit_count()==4 and a&A!=a]
    P=[L+[A],L]
    ztypes=sorted({T[a] for a in L})
    keys=[('z',t) for t in ztypes]+[(k,t) for k in (0,1) for t in reps if sum(t)<=4]
    ids={key:j for j,key in enumerate(keys)}
    n=len(keys)
    def z(a):return ids['z',T[a]]
    def h(k,x):return ids[k,T[x]]
    bd=np.array([[0,1] for _ in keys],dtype=np.int64)
    bd[z(B)]=[1,1]
    terms=[]; rhs=[]
    def row(coeff,r=0):
        acc=Counter()
        for v,w in coeff: acc[v]+=w
        terms.append(tuple(sorted((v,w) for v,w in acc.items() if w)))
        rhs.append(r)
    for t,x in reps.items():
        s=sum(t)
        if s>4:continue
        row([(h(1,x),1),(h(0,x),-1)])
        for k,F in enumerate(P):
            v=h(k,x)
            cs=[[a for a in F if (a&x)==y] for y in subs(x)]
            forced={f&x for f in ([B,A] if k==0 else [B])}
            bd[v,0]=int(len(forced)==1<<s or (x&X)==x and (not k or x!=X))
            bd[v,1]=int(all(cs))
            assert bd[v,0]<=bd[v,1]
            for g in G:
                b=x&g
                if b:
                    row([(v,1),(h(k,x^(b&-b)),-1)])
            # Necessary cell coverage, and a lower bound from missing cells:
            # every missing cell requires deleting *all* its candidates.
            # Only use cells not guaranteed by the pins.
            rest=[]
            for y,C in zip(subs(x),cs):
                if y in forced: continue
                row([(v,1)]+[(z(a),-1) for a in C])
                rest.append(C)
            if all(rest):
                from math import lcm
                d=lcm(*(len(C) for C in rest)) if rest else 1
                row([(v,-d)]+[(z(a),d//len(C)) for C in rest for a in C],
                    d*(len(rest)-1))
    # For every coordinate order downshift both H and its ambient P.
    # Downshifts preserve inclusion and cardinality and never enlarge Sh;
    # after one pass the result is a downset. Thus
    # |H| <= sum_{S in shifted(P)} 1[S shattered by H].
    # Average each order over permutations inside the pin incidence classes.
    # Also apply this to H without A. Repeated rows need be retained only once.
    members=[(ids['z',t],mult[t]) for t in ztypes]
    signatures=[set(),set()]
    groups=[[j for j in range(9) if g>>j&1] for g in G]
    def walk(left,F):
        if not any(left):
            for k,mask in enumerate(F):
                count=Counter()
                while mask:
                    bit=mask&-mask;mask-=bit
                    x=bit.bit_length()-1
                    assert x.bit_count()<=4
                    count[h(k,x)]+=1
                signatures[k].add(tuple(sorted(count.items())))
            return
        for g,m in enumerate(left):
            if not m:continue
            j=groups[g][-m];delta=1<<j
            new=[]
            for f in F:
                move=f&high[j]&~(f<<delta)
                new.append((f^move)|(move>>delta))
            ls=list(left);ls[g]-=1
            walk(ls,new)
    walk(list(map(len,groups)),[sum(1<<a for a in F) for F in P])
    for k in (0,1):
        for sig in signatures[k]:
            row(members+[(v,-w) for v,w in sig],-(k==0))
    coeff=np.zeros(n,np.int64)
    for v,w in members:coeff[v]+=252*w
    for t,x in reps.items():
        s=sum(t)
        if s<=4:
            # The only possible unowned shattered four-sets are subsets of
            # A; every shattered four-subset of A is unowned.
            coeff[h(0,x)]+=mult[t]*(-W[s]+42*int(s==4 and x&A==x))
    rr=[];cc=[];dd=[]
    for j,tr in enumerate(terms):
        for v,w in tr:
            rr.append(j);cc.append(v);dd.append(w)
    M=coo_matrix((dd,(rr,cc)),shape=(len(rhs),n),dtype=np.int64).tocsr()
    sol=linprog(-coeff,A_ub=M,b_ub=rhs,bounds=bd,method='highs')
    assert sol.success,sol.message
    # An arbitrary nonnegative rational dual, with its residual paid using
    # the exact box bounds, gives a valid upper bound. Use Python integers
    # even for large LCM coefficients.
    d=10**8
    dual=[max(0,round(-x*d)) for x in sol.ineqlin.marginals]
    rem=[d*int(x) for x in coeff]
    up=252*d
    for y,tr,r in zip(dual,terms,rhs):
        if not y:continue
        up+=y*int(r)
        for v,w in tr:rem[v]-=y*int(w)
    up+=sum(r*int(b[1 if r>0 else 0]) for r,b in zip(rem,bd))
    ans=Fraction(up,d)
    print("pin",(i,4,c),"order signatures",list(map(len,signatures)),
          "variables/rows",n,len(rhs),"exact upper",ans,"integer upper",up//d,flush=True)
    return up//d

ans=[test(i,c) for i in range(1,5) for c in range(max(0,i-1),min(i,3)+1)]
print("infeasible witness branches in this unrestricted-cardinality class:",
      sum(x<=0 for x in ans),"/",len(ans))
```
